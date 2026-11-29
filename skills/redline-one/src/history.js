// Resolved-notes history across Reviews, keyed by Response source (file path | session id).
// Store: <REDLINE_HOME|~>/.redline/history/<sha1(key)>.json = {key, items:[{id,anchor,text,round,replies}]}
import { anchorOf } from './core/anchor.js';
import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { join } from 'node:path';

export const historyFile = (key, home = homedir()) =>
  join(home ?? homedir(), '.redline', 'history', createHash('sha1').update(String(key)).digest('hex') + '.json');

export function loadHistory(key, home) {
  try {
    const j = JSON.parse(readFileSync(historyFile(key, home), 'utf8'));
    return Array.isArray(j.items) ? j.items.map((item) => {
      const { quote, before, after, ...rest } = item;
      return { ...rest, anchor: anchorOf(item) };
    }) : [];
  } catch { return []; }
}

export function saveHistory(key, items, home) {
  const f = historyFile(key, home);
  mkdirSync(join(f, '..'), { recursive: true });
  writeFileSync(f, JSON.stringify({ key, items }, null, 1));
}

// prev items + this round's new notes + replied threads [{id, reply}] -> new items (all resolved).
export function mergeHistory(prev, notes = [], threads = []) {
  const round = prev.reduce((m, h) => Math.max(m, h.round), 0) + 1;
  const items = prev.map((h) => {
    const { quote, before, after, ...rest } = h;
    return { ...rest, anchor: anchorOf(h), replies: [...(h.replies ?? [])] };
  });
  for (const { id, reply } of threads) {
    const h = items.find((x) => x.id === id);
    if (h && reply?.trim()) h.replies.push(reply.trim());
  }
  notes.forEach((n, i) => items.push({ id: `r${round}-${i + 1}`, anchor: anchorOf(n),
    text: n.text.trim(), round, replies: [] }));
  return items;
}
