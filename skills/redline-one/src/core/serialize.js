// Pure: markdown + redlines (+ note) -> CriticMarkup payload.
import { anchorOf, resolveAnchor } from './anchor.js';
export const NO_CHANGES = 'NO_CHANGES';
export const LEGEND = 'Legend (CriticMarkup): {--x--} delete x; {~~x~>y~~} replace x with y; {++y++} insert y; {==x==}{>>c<<} comment c on x; {--x--}{>>c<<} delete x, with reason c. A comment starting "[reopened]" revives an earlier-round comment (earlier: its text and replies; new: the reviewer\'s latest note).';

export function serialize(markdown, redlines = [], note = '', omitted = []) {
  note = note.trim();
  if (!redlines.length && !note && !omitted.length) return NO_CHANGES;
  const lost = [];
  redlines = redlines.flatMap((r) => {
    const p = resolveAnchor(markdown, r);
    if (p) return [{ ...r, ...p }];
    lost.push(r);
    return [];
  });
  const sorted = [...redlines].sort((a, b) => b.start - a.start || b.end - a.end);
  for (let i = 1; i < sorted.length; i++)
    if (sorted[i].end > sorted[i - 1].start) throw new Error('overlapping redlines');
  const edits = sorted.map((r) => {
    const q = markdown.slice(r.start, r.end);
    const t = r.text ?? '';
    const m = { delete: `{--${q}--}${t ? `{>>${t}<<}` : ''}`, replace: `{~~${q}~>${t}~~}`, insert: `{++${t}++}`, comment: `{==${q}==}{>>${t}<<}` }[r.op];
    if (m === undefined) throw new Error(`unknown op ${r.op}`);
    return { start: r.start, end: r.end, text: m };
  });
  edits.push(...omitted.map(({ start, end }) => ({ start, end, text: '' })));
  edits.sort((a, b) => b.start - a.start || b.end - a.end);
  let out = markdown;
  for (const e of edits) out = out.slice(0, e.start) + e.text + out.slice(e.end);
  if (lost.length)
    out += `\n\nUnanchored:\n${lost.map((r) => `- > ${anchorOf(r).quote.replace(/\n/g, ' ')} — ${r.text ?? `(${r.op})`}`).join('\n')}`;
  return `${LEGEND}\n\n${out}${note ? `\n\nNote: ${note}\n` : ''}`;
}

// Payload text for a reopened thread.
export function reopenedText(h, reply = '') {
  const q = (s) => `"${s.replace(/\s+/g, ' ')}"`;
  const earlier = [h.text, ...(h.replies ?? [])].map(q).join(' → ');
  return `[reopened] earlier: ${earlier}${reply.trim() ? ` — new: ${q(reply.trim())}` : ''}`;
}
