// Read both legacy flat anchors and the nested form used by Core and history.
export const anchorOf = ({ anchor, quote, before, after } = {}) => {
  const value = anchor ?? { quote, before, after };
  return { quote: value.quote ?? '', before: value.before ?? '', after: value.after ?? '' };
};

// Resolve a redline's offsets against markdown; null if unfindable.
export function resolveAnchor(md, r) {
  const { quote: q, before: b, after: a } = anchorOf(r);
  const ok = (s, e) => s >= 0 && e <= md.length && s <= e;
  if (ok(r.start, r.end) && md.slice(r.start, r.end) === q && (r.op !== 'insert' || !(b || a) ||
      (md.slice(0, r.start).endsWith(b) && md.startsWith(a, r.end)))) return { start: r.start, end: r.end };
  if (r.op === 'insert' && !q) { // locate by context only
    const i = b || a ? md.indexOf(b + a) : -1;
    return i < 0 ? null : { start: i + b.length, end: i + b.length };
  }
  if (!q) return null;
  const hits = [];
  for (let i = md.indexOf(q); i >= 0; i = md.indexOf(q, i + 1)) {
    const s = (b && md.slice(0, i).endsWith(b) ? 1 : 0) + (a && md.startsWith(a, i + q.length) ? 1 : 0);
    hits.push({ i, s });
  }
  if (!hits.length) return null;
  const hasOffset = Number.isSafeInteger(r.start);
  const near = (h) => hasOffset ? Math.abs(h.i - r.start) : 0;
  hits.sort((x, y) => y.s - x.s || near(x) - near(y));
  if (hits.length > 1 && (!hits[0].s || !hasOffset && hits[0].s === hits[1].s)) return null;
  return { start: hits[0].i, end: hits[0].i + q.length };
}
