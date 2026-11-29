// Tiny markdown -> HTML. Every text node is <span data-s=START data-e=END>; its text is
// exactly markdown.slice(START, END), so DOM offset + START = raw offset.
const esc = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
const span = (text, base) => (text ? `<span data-s="${base}" data-e="${base + text.length}">${esc(text)}</span>` : '');

// ponytail: no images, links only [t](http/mailto/relative), list nesting by indent only, LF only.
function inline(text, base) {
  let out = '', last = 0, m;
  const re = /`([^`]+)`|\*\*(.+?)\*\*|\*(.+?)\*|\[([^\]]+)\]\(([^)\s]+)\)/g;
  while ((m = re.exec(text))) {
    out += span(text.slice(last, m.index), base + last);
    if (m[1] !== undefined) out += `<code>${span(m[1], base + m.index + 1)}</code>`;
    else if (m[2] !== undefined) out += `<strong>${inline(m[2], base + m.index + 2)}</strong>`;
    else if (m[3] !== undefined) out += `<em>${inline(m[3], base + m.index + 1)}</em>`;
    else if (/^(https?:|mailto:|[^:]*$)/.test(m[5])) out += `<a href="${esc(m[5]).replace(/"/g, '&quot;')}" target="_blank" rel="noopener">${inline(m[4], base + m.index + 1)}</a>`;
    else out += span(m[0], base + m.index);
    last = m.index + m[0].length;
  }
  return out + span(text.slice(last), base + last);
}

function list(L, i, ind) {
  const re = /^(\s*)([-*+]|\d+[.)])\s+(.*)$/, tag = /^\s*\d/.test(L[i].t) ? 'ol' : 'ul', items = [];
  for (let m; i < L.length && (m = re.exec(L[i].t)) && m[1].length >= ind; ) {
    if (m[1].length > ind) {
      const [h, j] = list(L, i, m[1].length);
      items[items.length - 1] += h; i = j; continue;
    }
    items.push(inline(m[3], L[i].s + L[i].t.length - m[3].length)); i++;
  }
  return [`<${tag}>${items.map((x) => `<li>${x}</li>`).join('')}</${tag}>`, i];
}

export function render(md, onBlock, base = 0) {
  const lines = []; let pos = 0;
  for (const t of md.split('\n')) { lines.push({ t, s: pos + base }); pos += t.length + 1; }
  const html = []; let i = 0;
  const L = (n) => lines[n];
  const special = (t) => /^(```|#{1,6}\s|\s*([-*+]|\d+[.)])\s|\s*\|)/.test(t);
  while (i < lines.length) {
    const { t, s } = L(i); let m;
    if (!t.trim()) { i++; continue; }
    if (t.startsWith('```')) {
      const body = []; i++;
      while (i < lines.length && !L(i).t.startsWith('```')) { body.push(span(L(i).t, L(i).s)); i++; }
      i++;
      html.push(`<pre><code>${body.join('\n')}</code></pre>`);
    } else if ((m = /^(#{1,6})\s+(.*)$/.exec(t))) {
      html.push(`<h${m[1].length}>${inline(m[2], s + t.length - m[2].length)}</h${m[1].length}>`);
      i++;
    } else if (/^\s*([-*+]|\d+[.)])\s/.test(t)) {
      const [h, j] = list(lines, i, /^\s*/.exec(t)[0].length);
      html.push(h); i = j;
    } else if (/^\s*\|/.test(t) && i + 1 < lines.length && /^[\s|:-]+$/.test(L(i + 1).t) && L(i + 1).t.includes('-')) {
      const row = (ln, tag) => '<tr>' + [...ln.t.matchAll(/[^|]+/g)].map((c) => {
        const lead = c[0].length - c[0].trimStart().length;
        return `<${tag}>${inline(c[0].trim(), ln.s + c.index + lead)}</${tag}>`;
      }).join('') + '</tr>';
      const rows = [row(L(i), 'th')]; i += 2;
      while (i < lines.length && /^\s*\|/.test(L(i).t)) rows.push(row(L(i++), 'td'));
      html.push(`<table>${rows.join('')}</table>`);
    } else {
      const ps = [];
      while (i < lines.length && L(i).t.trim() && (!ps.length || !special(L(i).t))) { ps.push(inline(L(i).t, L(i).s)); i++; }
      html.push(`<p>${ps.join('\n')}</p>`);
    }
    if (onBlock) {
      const last = lines[Math.min(i, lines.length) - 1];
      onBlock(s, last.s + last.t.length, html.at(-1));
    }
  }
  return html.join('\n');
}
