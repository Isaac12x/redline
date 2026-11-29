import { createServer } from 'node:http';
import { readFileSync } from 'node:fs';
import { spawn } from 'node:child_process';
import { domainToASCII } from 'node:url';
import { randomBytes } from 'node:crypto';
import { resolve } from 'node:path';
import { readResponseSession } from './transcript.js';
import { loadHistory, saveHistory, mergeHistory } from './history.js';
import { buildDraft, selectDraft, serializeDraft } from './core/draft.js';
import { resolveAnchor } from './core/anchor.js';
import { reopenedText } from './core/serialize.js';
import { buildReview } from './core/track.js';
import { printQr } from './qr.js';
import { advertisedHost, bindAddressFromEnv } from './remote.js';
import { completeReview, reviewFiles, writeReviewState } from './review-state.js';

const CORE_MODULES = new Set(['render.js', 'surface.js', 'serialize.js', 'anchor.js', 'track.js', 'draft.js']);
const coreFiles = new URL('./core/', import.meta.url);
const reviewPage = readFileSync(new URL('./review.html', import.meta.url));

function sourceFor(file, agentHost, home) {
  const session = file ? null : readResponseSession(agentHost, process.cwd(), home);
  const responses = session?.responses ?? [];
  return { responses, markdown: file ? readFileSync(file, 'utf8') : responses.at(-1)?.text,
    key: file ? resolve(file) : session?.id };
}

function submissionFor(draft, input, history) {
  const { segments, comments, overallNote, threads = [] } = input;
  if (!Array.isArray(segments) || !Array.isArray(comments) || typeof overallNote !== 'string') throw new Error('invalid tracked edits');
  if (!Array.isArray(threads) || threads.some((thread) => !thread || typeof thread.id !== 'string' || typeof thread.reply !== 'string') || new Set(threads.map((thread) => thread.id)).size !== threads.length) throw new Error('invalid threads');
  for (const segment of segments) {
    if (!segment || !['orig', 'del', 'ins'].includes(segment.kind) || !Number.isSafeInteger(segment.b) || segment.b < 0 || typeof segment.text !== 'string') throw new Error('invalid tracked segment');
    if (segment.kind === 'ins') continue;
    if (!Number.isSafeInteger(segment.s) || !Number.isSafeInteger(segment.e) || segment.s < 0 || segment.e < segment.s || segment.e > draft.markdown.length || draft.markdown.slice(segment.s, segment.e) !== segment.text) throw new Error('tracked segment does not match the selected Draft');
  }
  const reopenedIds = new Set();
  const normalized = comments.map((comment) => {
    if (!comment || typeof comment.text !== 'string') throw new Error('invalid comment');
    if (comment.reopened) {
      if (typeof comment.threadId !== 'string' || !threads.some((thread) => thread.id === comment.threadId) || reopenedIds.has(comment.threadId)) throw new Error('invalid reopened comment');
      reopenedIds.add(comment.threadId);
      const item = history.find((entry) => entry.id === comment.threadId);
      const thread = threads.find((entry) => entry.id === comment.threadId);
      if (!item) throw new Error('invalid reopened comment');
      const position = resolveAnchor(draft.markdown, { op: 'comment', anchor: item.anchor });
      return { ...position, anchor: item.anchor, reopened: true, text: reopenedText(item, thread.reply) };
    }
    if (!Number.isSafeInteger(comment.start) || !Number.isSafeInteger(comment.end) || comment.start < 0 || comment.end < comment.start || comment.end > draft.markdown.length) throw new Error('invalid comment');
    return { start: comment.start, end: comment.end, text: comment.text };
  });
  if (reopenedIds.size !== threads.length || threads.some((thread) => !reopenedIds.has(thread.id))) throw new Error('invalid threads');
  const built = buildReview(draft.markdown, segments, normalized, overallNote);
  return { redlines: built.redlines, note: built.note, freshNotes: built.historyNotes, threads };
}

function createReviewHandler({ prefix, markdown, responses, key, home, armIdle, recordOutput, closeReview }) {
  let completed = false;
  const send = (req, res, code, type, body) => {
    if (!completed && req.method === 'GET' && code === 200) armIdle();
    res.writeHead(code, { 'content-type': type });
    res.end(body);
  };
  const acknowledge = (res, output) => {
    recordOutput(output);
    completed = true;
    res.once('close', () => closeReview(output));
    res.writeHead(200, { 'content-type': 'text/plain' });
    res.end('ok');
  };
  return (req, res) => {
    const requestPath = (req.url ?? '').split('?', 1)[0];
    const path = requestPath.startsWith(prefix + '/') ? requestPath.slice(prefix.length) : null;
    if (req.method === 'GET' && path === '/') return send(req, res, 200, 'text/html', reviewPage);
    if (req.method === 'GET' && path === '/doc') return send(req, res, 200, 'text/plain; charset=utf-8', markdown);
    if (req.method === 'GET' && path === '/responses') return send(req, res, 200, 'application/json', JSON.stringify(responses));
    if (req.method === 'GET' && path === '/history') return send(req, res, 200, 'application/json', JSON.stringify(loadHistory(key, home)));
    const moduleName = path?.startsWith('/core/') && path.slice('/core/'.length);
    if (req.method === 'GET' && CORE_MODULES.has(moduleName)) {
      try { return send(req, res, 200, 'text/javascript', readFileSync(new URL(moduleName, coreFiles))); }
      catch { return send(req, res, 404, 'text/plain', 'not found'); }
    }
    if (req.method === 'POST' && path === '/submit') {
      if (completed) return send(req, res, 409, 'text/plain', 'review already completed');
      let body = '';
      req.on('data', (chunk) => { body += chunk; });
      req.on('end', () => {
        if (completed) return res.writeHead(409).end('review already completed');
        try {
          const input = JSON.parse(body);
          const { responseIds } = input;
          let draft;
          if (responses.length && responseIds !== undefined) {
            if (!Array.isArray(responseIds) || !responseIds.length || new Set(responseIds).size !== responseIds.length || responseIds.some((id) => !responses.some((response) => response.id === id))) throw new Error('invalid responseIds');
            draft = selectDraft(responses, responseIds);
          } else draft = buildDraft([{ id: key, text: markdown }]);
          const previous = loadHistory(key, home);
          const { redlines, note, freshNotes, threads } = submissionFor(draft, input, previous);
          const payload = serializeDraft(draft, redlines, note);
          saveHistory(key, mergeHistory(previous, freshNotes, threads), home);
          acknowledge(res, payload);
        } catch (error) { send(req, res, 400, 'text/plain', String(error.message)); }
      });
      return;
    }
    if (req.method === 'POST' && path === '/cancel') {
      if (completed) return send(req, res, 409, 'text/plain', 'review already completed');
      return acknowledge(res, 'CANCELLED');
    }
    send(req, res, 404, 'text/plain', 'not found');
  };
}

export function serveReview({ reviewId, file, agentHost, home, fail }) {
  const files = reviewId && reviewFiles(reviewId, home);
  let source;
  try { source = sourceFor(file, agentHost, home); }
  catch { fail(`redline: cannot read ${file}`, 2); }
  const { responses, markdown, key } = source;
  if (markdown == null) fail('redline: no assistant Response found; usage: redline [file.md]', 2);

  const bindAddress = bindAddressFromEnv(process.env);
  const advertised = advertisedHost(bindAddress);
  if (bindAddress && !advertised) fail('redline: no usable non-internal interface address found for wildcard bind', 2);
  const prefix = bindAddress ? `/${randomBytes(16).toString('hex')}` : '';
  const timeoutValue = process.env.REDLINE_TIMEOUT;
  const timeout = Number(timeoutValue ?? 30 * 60 * 1000);
  const disabledLocalTimeout = !bindAddress && timeoutValue === '0';
  if (timeoutValue !== undefined && !/^\d+$/.test(timeoutValue) || !Number.isSafeInteger(timeout) || timeout < 0 || timeout > 2147483647 || timeout === 0 && !disabledLocalTimeout)
    fail('redline: REDLINE_TIMEOUT must be an integer from 1 to 2147483647 milliseconds', 2);

  let idleTimer, url;
  const armIdle = () => {
    if (!bindAddress || timeout === 0) return;
    clearTimeout(idleTimer);
    idleTimer = setTimeout(() => fail(`redline: timed out after ${timeout}ms of inactivity`, 1), timeout);
  };
  const recordOutput = (output) => {
    clearTimeout(idleTimer);
    if (files) completeReview(files, { output, url });
  };
  let server;
  const closeReview = (output) => {
    server.close();
    server.closeAllConnections();
    if (!reviewId) process.stdout.write(`${output}\n`);
  };
  server = createServer(createReviewHandler({ prefix, markdown, responses, key, home, armIdle, recordOutput, closeReview }));
  server.on('error', (error) => fail(`redline: ${error.message}`, 1));
  const onListening = () => {
    const address = advertised.includes(':') && !advertised.startsWith('[') ? `[${advertised}]` : advertised;
    const hostname = /[^\x00-\x7f]/.test(address) ? domainToASCII(address) || address : address;
    url = `http://${hostname}:${server.address().port}${prefix}/`;
    console.error(`redline listening on ${url}`);
    if (files) writeReviewState(files.ready, { url, pid: process.pid });
    if (!reviewId) printQr(url, bindAddress);
    if (!bindAddress && process.env.REDLINE_NO_OPEN !== '1') spawn('open', [url], { detached: true, stdio: 'ignore' }).on('error', () => {}).unref(); // ponytail: macOS only
    armIdle();
  };
  if (bindAddress === '::') server.listen({ host: bindAddress, port: 0, ipv6Only: false }, onListening);
  else server.listen(0, bindAddress || '127.0.0.1', onListening);
}
