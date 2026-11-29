import { serialize } from './serialize.js';
import { render } from './render.js';
import { resolveAnchor } from './anchor.js';
import { anchorContext } from './track.js';

// Entry inputs are chronological. Existing transcript IDs survive numbering.
export function responseFromText(item, index) {
  const number = index + 1;
  return typeof item === 'string' ? { id: number, number, text: item } : { id: item.id, number, text: item.text };
}

export function buildDraft(items) {
  if (!Array.isArray(items)) throw new Error('Draft needs at least one Response');
  return selectDraft(items.map(responseFromText));
}

export function selectDraft(sources, ids) {
  const responses = ids ? sources.filter(({ id }) => ids.includes(id)) : sources;
  if (!responses.length) throw new Error('Draft needs at least one Response');
  const marked = responses.length > 1;
  let markdown = '';
  const sections = responses.map(({ id, text, number }, i) => {
    const markerStart = markdown.length;
    if (marked) markdown += `<!-- from Response ${number} -->\n\n`;
    const start = markdown.length;
    markdown += text;
    if (i < responses.length - 1) markdown += '\n\n';
    return { id, start, end: start + text.length, markerStart, marked };
  });
  return { markdown, sections };
}

/** @param {(string | { id: string | number, text: string })[]} texts in chronological order
 * @param {(string | number)[]} [selectedIds] */
export function draftFromTexts(texts, selectedIds) {
  const responses = texts.map(responseFromText);
  const draft = selectDraft(responses, selectedIds);
  return { responses, selectedIds: selectedIds ?? responses.map(({ id }) => id), draft };
}

// Removing the last item also removes its preceding separator. Other items own the following one.
function omitRange(items, index, startKey) {
  const item = items[index];
  return index + 1 < items.length
    ? { start: item[startKey], end: items[index + 1][startKey] }
    : { start: items[index - 1].end, end: item.end };
}

function draftOmissions({ markdown, sections }, strikes) {
  const omitted = [], visible = [];
  sections.forEach((section, i) => {
    const blocks = [];
    render(markdown.slice(section.start, section.end), (start, end, html) => {
      const spans = [...html.matchAll(/data-s="(\d+)" data-e="(\d+)"/g)]
        .map(([, a, b]) => [section.start + Number(a), section.start + Number(b)]);
      const struck = spans.length > 0 && spans.every(([a, b]) => strikes.some((r) => r.start <= a && r.end >= b));
      blocks.push({ start: section.start + start, end: section.start + end, spans, struck });
    });
    if (blocks.length && blocks.every((block) => block.struck)) {
      omitted.push(omitRange(sections, i, 'markerStart'));
      return;
    }
    blocks.forEach((block, j) => {
      if (block.struck) omitted.push(omitRange(blocks, j, 'start'));
      else visible.push(...block.spans);
    });
  });
  // Adjacent removed items can share a separator.
  const merged = [];
  for (const range of omitted) {
    const last = merged.at(-1);
    if (last && range.start <= last.end) last.end = Math.max(last.end, range.end);
    else merged.push(range);
  }
  return { omitted: merged, visible };
}

export function serializeDraft(draft, redlines = [], note = '') {
  const { markdown, sections } = draft;
  if (sections.length === 1 || !redlines.some((r) => r.op === 'delete')) return serialize(markdown, redlines, note);
  const anchored = redlines.map((r) => {
    const pos = resolveAnchor(markdown, r);
    return pos ? { ...r, ...pos } : { ...r, unresolved: true };
  });
  const { omitted, visible } = draftOmissions(draft, anchored.filter((r) => !r.unresolved && r.op === 'delete'));
  if (!omitted.length) return serialize(markdown, redlines, note);
  const kept = anchored.flatMap((r) => {
    if (r.unresolved || !omitted.some(({ start, end }) =>
      r.start < end && (r.end > start || r.start === r.end && r.start === start))) return [r];
    if (r.op !== 'delete') return [];
    return visible.flatMap(([a, b]) => {
      const start = Math.max(r.start, a), end = Math.min(r.end, b);
      return start < end ? [{ ...r, start, end, anchor: anchorContext(markdown, start, end) }] : [];
    });
  });
  return serialize(markdown, kept, note, omitted);
}
