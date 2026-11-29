// Last assistant text from newest session transcript for a cwd.
import { readFileSync, readdirSync, statSync, realpathSync } from 'node:fs';
import { homedir } from 'node:os';
import { join, basename, resolve } from 'node:path';
import { responseFromText } from './core/draft.js';

// Pure: JSONL string -> text of last assistant entry that has text blocks (skips tool_use-only), or null.
export function lastAssistantText(jsonl) {
  return assistantTexts(jsonl).at(-1) ?? null;
}

export function transcriptDir(cwd, home = homedir()) {
  return join(home, '.claude', 'projects', cwd.replace(/[/.]/g, '-'));
}

const normalizeCwd = (cwd) => { try { return realpathSync(cwd); } catch { return resolve(cwd); } };
const textOf = (content) => typeof content === 'string' ? content : Array.isArray(content) ? content.filter((b) => b && typeof b === 'object' && (b.type === 'text' || b.type === 'output_text')).map((b) => b.text).join('\n') : '';
const assistantTexts = (jsonl) => jsonl.split('\n').flatMap((line) => {
  let entry;
  try { entry = JSON.parse(line); } catch { return []; }
  if (!entry || typeof entry !== 'object') return [];
  const text = entry.type === 'assistant' && !entry.isSidechain ? textOf(entry.message?.content) : '';
  return text.trim() ? [text] : [];
});

const sessionResponses = (texts, sessionId) => texts.map((text, index) =>
  responseFromText({ id: `${sessionId}:${index}`, text }, index));

export function claudeResponses(jsonl, sessionId = 'session') {
  return sessionResponses(assistantTexts(jsonl), sessionId);
}

export function parseCodex(jsonl, cwd, sessionId = 'session') {
  cwd = normalizeCwd(cwd);
  const lines = jsonl.split('\n');
  let matchesCwd = false, subagent = false, id = sessionId;
  const entries = [];
  for (let index = 0; index < lines.length; index++) {
    let entry;
    try { entry = JSON.parse(lines[index]); } catch { continue; }
    if (!entry || typeof entry !== 'object') continue;
    if (entry.type === 'session_meta') {
      const meta = entry.payload && typeof entry.payload === 'object' ? entry.payload : entry;
      matchesCwd = typeof meta.cwd === 'string' && normalizeCwd(meta.cwd) === cwd;
      id = meta.id ?? sessionId;
      subagent = Boolean(meta.parent_session_id || meta.subagent || meta.agent_id || meta.source?.subagent || meta.source === 'subagent');
    }
    if (entry.type === 'response_item') {
      const item = entry.payload && typeof entry.payload === 'object' ? entry.payload : entry;
      if (item.type !== 'message' || item.role !== 'assistant') continue;
      const text = textOf(item.content);
      if (text.trim()) entries.push(text);
    }
  }
  return { id, responses: matchesCwd && !subagent ? sessionResponses(entries, id) : [] };
}

function filesUnder(dir) {
  try {
    return readdirSync(dir, { withFileTypes: true }).flatMap((entry) => {
      const path = join(dir, entry.name);
      return entry.isDirectory() ? filesUnder(path) : entry.isFile() && entry.name.endsWith('.jsonl') ? [path] : [];
    });
  } catch { return []; }
}

const hosts = {
  claude: {
    files(cwd, home) {
      const dir = transcriptDir(cwd, home);
      try { return readdirSync(dir).filter((name) => name.endsWith('.jsonl')).map((name) => join(dir, name)); } catch { return []; }
    },
    read(jsonl, cwd, fileId) { return { id: fileId, responses: claudeResponses(jsonl, fileId) }; },
  },
  codex: {
    files(_cwd, home) { return filesUnder(join(home, '.codex', 'sessions')).filter((file) => basename(file).startsWith('rollout-')); },
    read: parseCodex,
  },
};

function readSession(file, host, cwd) {
  let jsonl;
  try { jsonl = readFileSync(file, 'utf8'); } catch { return null; }
  const { id, responses } = hosts[host].read(jsonl, cwd, basename(file, '.jsonl'));
  return responses.length ? { id, responses } : null;
}

// Responses from the requested Host; cwd matching falls back across both Hosts.
export function readResponseSession(host, cwd = process.cwd(), home = homedir()) {
  const names = Object.keys(hosts);
  const load = (names) => {
    const candidates = [];
    for (const name of names) for (const file of hosts[name].files(cwd, home)) {
      try { candidates.push({ name, file, mtime: statSync(file).mtimeMs }); } catch {}
    }
    candidates.sort((a, b) => b.mtime - a.mtime);
    for (const { name, file } of candidates) {
      const selected = readSession(file, name, cwd);
      if (selected) return selected;
    }
    return null;
  };
  return names.includes(host) ? load([host]) ?? load(names.filter((name) => name !== host)) : load(names);
}
