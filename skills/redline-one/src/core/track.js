// Pure (no DOM): tracked-change segments + comments -> redlines. Testable in node.
import { anchorOf } from './anchor.js';
// Segment, in document order: {kind:'orig'|'del'|'ins', s, e, text, b}
//   orig/del: source range [s,e). ins: text only. b: id of the enclosing block (paragraph, li...).
export const anchorContext = (md, a, b) => ({ quote: md.slice(a, b), before: md.slice(Math.max(0, a - 40), a), after: md.slice(b, b + 40) });
export const ctx = (md, a, b) => ({ anchor: anchorContext(md, a, b) });

const blank = (md, a, b) => !md.slice(a, b).trim();

// Source offset for a pure insertion run sitting between segs[i-1] and segs[j].
function pointFor(prev, next, b) {
  if (prev && prev.b === b) return prev.e; // end of / inside its own block text
  if (next && next.b === b) return next.s; // start of its block
  return prev ? prev.e : next ? next.s : 0;
}

// Remove blocker [s,e) (a point if s===e) from [a,z); returns remaining pieces.
function subtract(a, z, k) {
  if (k.start === k.end) return k.start > a && k.start < z ? [[a, k.start], [k.start, z]] : [[a, z]];
  if (k.start >= z || k.end <= a) return [[a, z]];
  return [[a, k.start], [k.end, z]].filter(([x, y]) => y > x && x >= a && y <= z);
}

export function extract(md, segs, comments = []) {
  const edits = [];
  for (let i = 0, j; i < segs.length; i = j) {
    for (j = i; j < segs.length && segs[j].kind !== 'orig'; j++);
    if (j === i) { j++; continue; }
    const dels = []; let text = '', b;
    for (const g of segs.slice(i, j)) {
      if (g.kind === 'ins') { text += g.text; b ??= g.b; continue; }
      const l = dels[dels.length - 1];
      if (l && g.s >= l.e && blank(md, l.e, g.s)) l.e = g.e; else dels.push({ s: g.s, e: g.e });
    }
    dels.forEach((d, k) => edits.push(k === 0 && text // adjacent del+ins => replace (Word-style)
      ? { op: 'replace', start: d.s, end: d.e, text } : { op: 'delete', start: d.s, end: d.e }));
    if (!dels.length && text) {
      const p = pointFor(segs[i - 1], segs[j], b);
      edits.push({ op: 'insert', start: p, end: p, text });
    }
  }
  const blockers = [...edits], out = [...edits], notes = [];
  for (const c of comments) {
    const text = (c.text ?? '').trim();
    if (!text) continue;
    const own = edits.find((k) => k.op === 'delete' && k.start <= c.start && c.end <= k.end); // comment on struck text rides on the delete
    if (own) {
      own.text = own.text ? `${own.text}; ${text}` : text;
      if (c.reopened) own.reopened = true;
      continue;
    }
    let pieces = [[c.start, c.end]];
    for (const k of blockers) pieces = pieces.flatMap(([a, z]) => subtract(a, z, k));
    // ponytail: overlap is illegal in CriticMarkup; keep the longest clean piece, else fold into the note
    pieces.sort((x, y) => y[1] - y[0] - (x[1] - x[0]));
    if (!pieces.length || pieces[0][1] <= pieces[0][0]) { notes.push(`Comment on "${md.slice(c.start, c.end).replace(/\n/g, ' ')}": ${text}`); continue; }
    const [start, end] = pieces[0];
    const r = { op: 'comment', start, end, text };
    if (c.reopened) r.reopened = true;
    blockers.push(r); out.push(r);
  }
  return { redlines: out.map((r) => ({ ...r, anchor: anchorContext(md, r.start, r.end) })), note: notes.join('\n') };
}

// One canonical derivation for both the browser's preview and server submission.
export function buildReview(md, segs, comments = [], overallNote = '') {
  const positioned = comments.filter((c) => Number.isSafeInteger(c.start) && Number.isSafeInteger(c.end));
  const { redlines, note } = extract(md, segs, positioned);
  for (const c of comments) if (c.reopened && !Number.isSafeInteger(c.start))
    redlines.push({ op: 'comment', anchor: anchorOf(c), reopened: true, text: c.text });
  const historyNotes = comments.filter((c) => !c.reopened && c.text?.trim() && Number.isSafeInteger(c.start) && Number.isSafeInteger(c.end))
    .map((c) => ({ ...ctx(md, c.start, c.end), text: c.text.trim() }));
  return { redlines, note: [overallNote.trim(), note].filter(Boolean).join('\n'), historyNotes };
}
