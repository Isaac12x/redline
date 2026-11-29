#!/usr/bin/env node
// redline [file.md] (default: last assistant text in session transcript): serve Surface until Submit or Cancel.
import { accessSync, constants, mkdirSync, chmodSync, rmSync, statSync } from 'node:fs';
import { spawn } from 'node:child_process';
import { randomUUID } from 'node:crypto';
import { resolve, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';
import { printQr } from '../src/qr.js';
import { bindAddressFromEnv } from '../src/remote.js';
import { completeReview, readReviewState, reviewFiles, waitForReview } from '../src/review-state.js';
import { serveReview } from '../src/review-server.js';

const cliPath = fileURLToPath(import.meta.url);
const args = process.argv.slice(2);
const home = process.env.REDLINE_HOME || undefined;
const validId = (id) => /^[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$/i.test(id ?? '');
const exitWithError = (message, code) => { console.error(message); process.exit(code); };
const failReview = (id) => (message, code) => {
  completeReview(reviewFiles(id, home), { error: message, code });
  exitWithError(message, code);
};

function checkStoredError(record, discardFile) {
  if (!record.error) return;
  if (discardFile) rmSync(discardFile, { force: true });
  exitWithError(record.error, record.code ?? 1);
}

function parseOptions(values) {
  let file = null, agentHost = null;
  for (let i = 0; i < values.length; i++) {
    if (values[i] === '--host') {
      if (!values[i + 1] || values[i + 1].startsWith('--')) return { file, agentHost, error: '--host requires a value' };
      agentHost = values[++i];
    } else if (!values[i].startsWith('--')) file ??= values[i];
  }
  return { file, agentHost };
}

function checkFile(file, fail = exitWithError) {
  if (!file) return;
  try { accessSync(file, constants.R_OK); if (!statSync(file).isFile()) throw new Error('not a file'); }
  catch { fail(`redline: cannot read ${file}`, 2); }
}

async function wait(id, timeout) {
  const state = await waitForReview(reviewFiles(id, home), timeout);
  if (state.status === 'missing') exitWithError(`redline: review ${id} was not found`, 2);
  if (state.status === 'server-exited') exitWithError(`redline: review ${id} server exited before the review was submitted`, 1);
  if (state.status === 'timed-out') exitWithError(`redline: review ${id} is still waiting`, 3);
  if (state.status !== 'completed') exitWithError('redline: invalid review state', 1);
  checkStoredError(state.result);
  process.stdout.write(`${state.result.output}\n`);
  process.exit(0);
}

async function start(file, agentHost) {
  checkFile(file);
  const id = randomUUID();
  const files = reviewFiles(id, home);
  const stateDir = dirname(files.ready);
  mkdirSync(stateDir, { recursive: true, mode: 0o700 });
  chmodSync(stateDir, 0o700);
  const child = spawn(process.execPath, [cliPath, '--serve', id, ...(file ? ['--file', resolve(file)] : []), ...(agentHost ? ['--host', agentHost] : [])], {
    cwd: process.cwd(), env: process.env, detached: true, stdio: 'ignore',
  });
  let spawnError;
  child.once('error', (error) => { spawnError = error; });
  child.unref();
  const started = Date.now();
  let record;
  while (!(record = readReviewState(files.ready) ?? readReviewState(files.result)) && !spawnError && Date.now() - started < 10000)
    await new Promise((resolve) => setTimeout(resolve, 50));
  if (spawnError) exitWithError(`redline: ${spawnError.message}`, 1);
  if (!record) exitWithError('redline: server failed to start', 1);
  checkStoredError(record, files.result);
  process.stdout.write(`Review id: ${id}\nURL: ${record.url}\n`);
  printQr(record.url, bindAddressFromEnv(process.env));
  process.exit(0);
}

function serve(id, file, agentHost) {
  const fail = id ? failReview(id) : exitWithError;
  checkFile(file, fail);
  serveReview({ reviewId: id, file, agentHost, home, fail });
}

async function main() {
  if (args[0] === 'wait') {
    const id = args[1], timeoutIndex = args.indexOf('--timeout');
    const timeout = timeoutIndex < 0 ? Infinity : Number(args[timeoutIndex + 1]);
    if (!validId(id) || timeoutIndex >= 0 && (!Number.isSafeInteger(timeout) || timeout < 1)) exitWithError('redline: usage: redline wait <id> [--timeout ms]', 2);
    return wait(id, timeout);
  }
  if (args[0] === 'start') {
    const { file, agentHost, error } = parseOptions(args.slice(1));
    if (error) exitWithError(`redline: ${error}`, 2);
    return start(file, agentHost);
  }
  if (args[0] === '--serve') {
    const id = args[1];
    if (!validId(id)) exitWithError('redline: invalid review id', 2);
    const { file, agentHost, error } = parseOptions(args.slice(2));
    if (error) failReview(id)(`redline: ${error}`, 2);
    return serve(id, file, agentHost);
  }
  const { file, agentHost, error } = parseOptions(args);
  if (error) exitWithError(`redline: ${error}`, 2);
  serve(null, file, agentHost);
}

await main();
