// Browser Surface: Word-style Track Changes on a contenteditable page. Plain ES module, no deps.
// The DOM is the model: <span data-s data-e> = original text, <del> wraps original spans, <ins> = new text.
// Every edit is intercepted at beforeinput, so the browser never mutates original text itself.
import { render } from './render.js';
import { buildReview } from './track.js';
import { anchorOf, resolveAnchor } from './anchor.js';
import { reopenedText } from './serialize.js';
import { responseFromText, selectDraft } from './draft.js';

// Floating-box placement: centred on rect, above (or below if no room / preferred), clamped to the viewport.
// `top` = lowest y the box may touch (e.g. bottom of a sticky bar).
export function bubblePos({ rect, w, h, vw, vh, top = 0, gap = 8, prefer = 'above' }) {
  const pad = 8;
  const ya = rect.top - gap - h, yb = rect.bottom + gap;
  const fitsA = ya >= top, fitsB = yb + h <= vh - pad;
  const below = prefer === 'below' ? fitsB || !fitsA : !fitsA;
  const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));
  return { left: clamp(rect.left + rect.width / 2 - w / 2, pad, vw - w - pad), top: clamp(below ? yb : ya, top, vh - h - pad), below };
}

const BLOCK = 'p,li,h1,h2,h3,h4,h5,h6,td,th,pre';
const spanBase = (sp) => +(sp.closest('[data-response],[data-marker]')?.dataset.base ?? 0);
const spanStart = (sp) => +sp.dataset.s + spanBase(sp), spanEnd = (sp) => +sp.dataset.e + spanBase(sp);

// DOM Range -> raw offsets, via the data-s/data-e spans it touches. null if none.
export function selectionOffsets(range, root) {
  let start = null, end = null;
  for (const sp of root.querySelectorAll('[data-s]')) {
    if (!range.intersectsNode(sp)) continue;
    const s = spanStart(sp), t = sp.firstChild;
    const a = s + (t === range.startContainer ? range.startOffset : 0);
    const b = s + (t === range.endContainer ? range.endOffset : +sp.dataset.e - +sp.dataset.s);
    if (b <= a && !(start === null && t === range.startContainer)) continue;
    if (start === null) start = a;
    end = b;
  }
  return start === null || end <= start ? null : [start, end];
}

// DOM -> segment list for track.js extract().
export function domSegments(root) {
  const ids = new Map(), segs = [], w = document.createTreeWalker(root, NodeFilter.SHOW_TEXT);
  for (let t; (t = w.nextNode()); ) {
    if (!t.data) continue;
    const el = t.parentElement, blk = el.closest(BLOCK);
    if (!ids.has(blk)) ids.set(blk, ids.size);
    const b = ids.get(blk);
    if (el.closest('ins')) segs.push({ kind: 'ins', text: t.data, b });
    else if (el.dataset.s !== undefined) segs.push({ kind: el.closest('del') ? 'del' : 'orig', s: spanStart(el), e: spanEnd(el), text: t.data, b });
  }
  return segs;
}

function offsetsToRanges(root, a, b) {
  const out = [];
  for (const sp of root.querySelectorAll('[data-s]')) {
    const s = spanStart(sp), e = spanEnd(sp);
    if (e <= a || s >= b) continue;
    const r = new Range();
    r.setStart(sp.firstChild, Math.max(a, s) - s);
    r.setEnd(sp.firstChild, Math.min(b, e) - s);
    out.push(r);
  }
  return out;
}

const setCaret = ({ n, o }) => { const r = document.createRange(); r.setStart(n, o); r.collapse(true); const s = getSelection(); s.removeAllRanges(); s.addRange(r); };
const idx = (n) => [...n.parentNode.childNodes].indexOf(n);
const blockOf = (n) => (n.nodeType === 3 ? n.parentElement : n).closest?.(BLOCK) ?? null;

function splitSpan(sp, off) {
  const s = +sp.dataset.s, t = sp.firstChild.data, r = sp.cloneNode(false);
  r.textContent = t.slice(off); r.dataset.s = s + off;
  sp.dataset.e = s + off; sp.firstChild.data = t.slice(0, off);
  const d = sp.parentElement;
  if (d.tagName === 'DEL') { const d2 = d.cloneNode(false); d2.append(r); d.after(d2); } else sp.after(r);
  return r;
}

function trackDelete(units, atEnd) {
  const targets = units.map(([t, a, b]) => {
    if (t.parentElement.closest('ins')) { if (b < t.length) t.splitText(b); return a > 0 ? t.splitText(a) : t; }
    const sp = t.parentElement;
    if (b < t.length) splitSpan(sp, b);
    return a > 0 ? splitSpan(sp, a) : sp;
  });
  const m1 = document.createComment(''), m2 = document.createComment(''), insEls = new Set();
  targets[0].before(m1); targets[targets.length - 1].after(m2);
  for (const x of targets) {
    if (x.nodeType === 3) { insEls.add(x.parentElement.closest('ins')); x.remove(); }
    else { const d = document.createElement('del'); x.replaceWith(d); d.append(x); }
  }
  for (const i of insEls) if (!i.textContent) i.replaceWith(...i.childNodes);
  const [keep, drop] = atEnd ? [m2, m1] : [m1, m2];
  drop.remove();
  const p = keep.parentNode; let pt = { n: p, o: idx(keep) };
  if (p.tagName === 'INS') {
    if (keep.previousSibling?.nodeType === 3) pt = { n: keep.previousSibling, o: keep.previousSibling.length };
    else if (keep.nextSibling?.nodeType === 3) pt = { n: keep.nextSibling, o: 0 };
  }
  keep.remove();
  return pt;
}

function boundary({ n, o }) {
  if (n.nodeType === 3) {
    const ins = n.parentElement.closest('ins'), sp = n.parentElement.closest('[data-s]');
    if (sp && !ins && o > 0 && o < n.length) splitSpan(sp, o);
    const top = ins ?? (sp ? sp.closest('del') || sp : n);
    return [top.parentNode, o === 0 ? idx(top) : idx(top) + 1];
  }
  const wrap = n.closest?.('del,ins.nl');
  return wrap ? [wrap.parentNode, o === 0 ? idx(wrap) : idx(wrap) + 1] : [n, o];
}

function insertText(pt, text) {
  const { n, o } = pt, own = n.nodeType === 3 && n.parentElement.closest('ins:not(.nl)');
  if (own) { n.insertData(o, text); return { n, o: o + text.length }; }
  const [parent, i] = boundary(pt), prev = parent.childNodes[i - 1], next = parent.childNodes[i];
  const plain = (x) => x?.tagName === 'INS' && !x.classList.contains('nl');
  if (plain(prev)) { const t = prev.lastChild; t.appendData(text); return { n: t, o: t.length }; }
  if (plain(next)) { const t = next.firstChild; t.insertData(0, text); return { n: t, o: text.length }; }
  const e = document.createElement('ins'); e.textContent = text;
  parent.insertBefore(e, next ?? null);
  return { n: e.firstChild, o: text.length };
}

function insertAny(pt, text) {
  for (const part of text.split(/(\n)/)) {
    if (part === '\n') {
      const [parent, i] = boundary(pt), e = document.createElement('ins');
      e.className = 'nl'; e.textContent = '\n';
      parent.insertBefore(e, parent.childNodes[i] ?? null);
      pt = { n: parent, o: idx(e) + 1 };
    } else if (part) pt = insertText(pt, part);
  }
  return pt;
}

function renderDraft(doc, draft, sourceNodes) {
  const fragment = document.createDocumentFragment();
  for (const section of draft.sections) {
    const id = String(section.id);
    if (section.marked) {
      const marker = document.createElement('div'); marker.dataset.marker = ''; marker.dataset.base = section.markerStart;
      marker.style.display = 'contents'; marker.innerHTML = render(draft.markdown.slice(section.markerStart, section.start)); fragment.append(marker);
    }
    let node = sourceNodes.get(id);
    if (!node) {
      node = document.createElement('div');
      node.innerHTML = render(draft.markdown.slice(section.start, section.end));
      sourceNodes.set(id, node);
    }
    node.dataset.response = id; node.dataset.base = section.start; node.style.display = 'contents';
    fragment.append(node);
  }
  doc.replaceChildren(fragment);
  for (const [id, node] of sourceNodes) if (node.parentNode !== doc) sourceNodes.delete(id);
}

function remapComment(comment, oldSections, newSections) {
  if (comment.start == null || comment.end == null) return { status: 'active', comment };
  const sectionAt = (sections, offset) => sections.find((section) => offset >= section.start && offset <= section.end);
  const byId = new Map(newSections.map((section) => [section.id, section]));
  const oldStart = sectionAt(oldSections, comment.start), oldEnd = sectionAt(oldSections, comment.end);
  const start = byId.get(oldStart?.id), end = byId.get(oldEnd?.id);
  if (!oldStart || !oldEnd) return { status: 'active', comment };
  if (!start || !end) return { status: 'hidden', saved: { comment, startId: oldStart.id, endId: oldEnd.id,
    startOffset: comment.start - oldStart.start, endOffset: comment.end - oldEnd.start } };
  return { status: 'active', comment: { ...comment, start: comment.start + start.start - oldStart.start, end: comment.end + end.start - oldEnd.start } };
}

function anchorHistory(history, markdown) {
  return history.map((item) => ({ ...item, pos: resolveAnchor(markdown, { op: 'comment', anchor: anchorOf(item) }) }));
}

function mountTooltips(root, tip, signal) {
  let target = null, timer;
  const hide = () => { clearTimeout(timer); tip.classList.remove('on'); target?.removeAttribute('aria-describedby'); target = null; };
  const show = (node, delay) => {
    const el = node.closest?.('[data-tip]'); if (!el || el === target) return;
    hide();
    timer = setTimeout(() => {
      if (!el.isConnected) return;
      const [text, key] = el.dataset.tip.split(' — '); tip.replaceChildren(text);
      if (key) { const k = document.createElement('kbd'); k.textContent = key; tip.append(k); }
      const p = bubblePos({ rect: el.getBoundingClientRect(), w: tip.offsetWidth, h: tip.offsetHeight, vw: innerWidth, vh: innerHeight, gap: 6,
        prefer: el.closest('.bubble') ? 'above' : 'below' });
      tip.style.left = p.left + 'px'; tip.style.top = p.top + 'px'; tip.style.setProperty('--dy', p.below ? '-3px' : '3px');
      el.setAttribute('aria-describedby', tip.id); target = el; tip.classList.add('on');
    }, delay);
  };
  const onOver = (e) => show(e.target, 450), onOut = (e) => { if (!e.relatedTarget || !target?.contains(e.relatedTarget)) hide(); };
  const onFocus = (e) => { if (e.target.matches?.(':focus-visible')) show(e.target, 150); };
  root.addEventListener('mouseover', onOver, { signal }); root.addEventListener('mouseout', onOut, { signal });
  root.addEventListener('focusin', onFocus, { signal }); root.addEventListener('focusout', hide, { signal }); root.addEventListener('mousedown', hide, { signal });
  return hide;
}

function mountSelectionBubble(root, doc, bub, bar, { mod, selRange, unitsIn, strike, addComment, toast, tipHide }, signal) {
  const listen = (target, type, fn, options = {}) => target.addEventListener(type, fn,
    { ...(typeof options === 'boolean' ? { capture: options } : options), signal });
  let down = false, raf = 0;
  const hide = () => bub.classList.remove('on');
  const update = () => {
    const range = selRange(), rect = range && !range.collapsed && root.dataset.view === 'all' && !down ? range.getBoundingClientRect() : null;
    if (!rect || (!rect.width && !rect.height) || rect.bottom < 0 || rect.top > innerHeight) return hide();
    const dead = !unitsIn(range).length, strikeButton = bub.querySelector('.bst');
    strikeButton.setAttribute('aria-disabled', dead); strikeButton.dataset.tip = dead ? 'Already struck through' : `Strike through — ${mod}⇧X`;
    const p = bubblePos({ rect, w: bub.offsetWidth, h: bub.offsetHeight, vw: innerWidth, vh: innerHeight, top: bar.getBoundingClientRect().bottom + 6 });
    bub.style.left = p.left + 'px'; bub.style.top = p.top + 'px'; bub.dataset.side = p.below ? 'below' : 'above';
    bub.classList.add('on');
  };
  const soon = () => { clearTimeout(raf); raf = setTimeout(update, 16); };
  const onDocDown = () => { down = true; };
  const onMouseDown = (e) => { if (!bub.contains(e.target)) hide(); };
  const onMouseUp = () => { if (down) { down = false; soon(); } };
  const onKey = (e) => {
    if (e.key === 'Escape') { hide(); tipHide(); }
    else if (!(e.metaKey || e.ctrlKey || e.altKey) && (e.key.length === 1 || /^(Enter|Backspace|Delete)$/.test(e.key))) hide();
  };
  listen(document, 'selectionchange', soon);
  listen(window, 'scroll', soon, { capture: true, passive: true }); listen(window, 'resize', soon);
  listen(doc, 'mousedown', onDocDown); listen(document, 'mousedown', onMouseDown, true); listen(document, 'mouseup', onMouseUp);
  listen(root, 'keydown', onKey);
  bub.onmousedown = (e) => e.preventDefault();
  for (const [selector, action] of [['.bst', strike], ['.bcm', addComment], ['.brp', () => { doc.focus({ preventScroll: true }); toast('Type to replace the selection'); }]]) {
    bub.querySelector(selector).onclick = () => { tipHide(); action(); hide(); };
  }
  return { hide, dispose() { clearTimeout(raf); } };
}

function wireReviewControls(root, doc, { send, cancel, share, togglePane, addComment, strike, setView, undo, redo }, signal) {
  root.querySelector('.send').onclick = send;
  root.querySelector('.cancel').onclick = cancel;
  if (share) root.querySelector('.share').onclick = share;
  root.querySelector('.tg').onclick = togglePane;
  for (const [selector, action] of [['.cm', addComment], ['.st', strike]]) {
    const button = root.querySelector(selector); button.onmousedown = (e) => e.preventDefault(); button.onclick = action;
  }
  for (const button of root.querySelectorAll('.seg button')) button.onclick = () => setView(button.dataset.v, button);
  const onKey = (e) => {
    const mod = e.metaKey || e.ctrlKey;
    if (mod && e.key === 'Enter') { e.preventDefault(); send(); }
    else if (mod && e.altKey && e.code === 'KeyM') { e.preventDefault(); addComment(); }
    else if (mod && e.shiftKey && !e.altKey && e.code === 'KeyX' && e.target.tagName !== 'TEXTAREA') { e.preventDefault(); strike(); }
    else if (mod && e.target === doc && !e.altKey && ['z', 'y'].includes(e.key.toLowerCase())) {
      e.preventDefault(); e.key.toLowerCase() === 'y' || e.shiftKey ? redo() : undo();
    }
  };
  root.addEventListener('keydown', onKey, { signal });
}

function mountTrackedEditor(doc, { view, checkpoint, resetKind, undo, redo, getLastRange, refresh, toast }, signal) {
  const live = () => {
    const out = [], walker = document.createTreeWalker(doc, NodeFilter.SHOW_TEXT);
    for (let text; (text = walker.nextNode()); ) {
      const parent = text.parentElement;
      if (text.data && (parent.closest('ins') || (parent.dataset.s !== undefined && !parent.closest('del')))) out.push(text);
    }
    return out;
  };
  function liveUnit(point, direction) {
    const range = document.createRange(); range.setStart(point.n, point.o); range.collapse(true);
    const block = blockOf(point.n); let best = null;
    const keep = (unit) => (unit && (!block || blockOf(unit[0]) === block ? unit : null));
    for (const text of live()) {
      if (text === point.n) {
        if (direction > 0) { if (point.o < text.length) return keep([text, point.o, point.o + 1]); continue; }
        if (point.o > 0) best = [text, point.o - 1, point.o];
        break;
      }
      if (range.comparePoint(text, text.length) < 0) { if (direction < 0) best = [text, text.length - 1, text.length]; continue; }
      if (direction > 0 && range.comparePoint(text, 0) > 0) best = [text, 0, 1];
      break;
    }
    return keep(best);
  }
  function extend(point, direction, word) {
    let current = point, seen = false;
    for (let n = 0; n < 500; n++) {
      const unit = liveUnit(current, direction); if (!unit) break;
      const whitespace = /\s/.test(unit[0].data[unit[1]]);
      if (word && seen && whitespace) break;
      if (word && !whitespace) seen = true;
      current = direction < 0 ? { n: unit[0], o: unit[1] } : { n: unit[0], o: unit[2] };
      if (!word) break;
    }
    if (current === point) return null;
    const range = document.createRange(), [start, end] = direction < 0 ? [current, point] : [point, current];
    range.setStart(start.n, start.o); range.setEnd(end.n, end.o);
    return range;
  }
  function unitsIn(range) {
    const out = [];
    for (const text of live()) {
      if (!range.intersectsNode(text)) continue;
      const start = text === range.startContainer ? range.startOffset : 0, end = text === range.endContainer ? range.endOffset : text.length;
      if (end > start) out.push([text, start, end]);
    }
    return out;
  }
  let lastEnd = null;
  function apply(range, text, backward) {
    let point;
    if (!range.collapsed) {
      const units = unitsIn(range);
      point = units.length ? trackDelete(units, !backward) : { n: range.endContainer, o: range.endOffset };
    } else point = { n: range.startContainer, o: range.startOffset };
    if (text) point = insertAny(point, text);
    setCaret(point); lastEnd = point;
    refresh();
  }
  const selRange = () => { const selection = getSelection(), range = selection.rangeCount && selection.getRangeAt(0); return range && doc.contains(range.commonAncestorContainer) ? range : null; };
  const toRange = (source) => { const range = document.createRange(); range.setStart(source.startContainer, source.startOffset); range.setEnd(source.endContainer, source.endOffset); return range; };
  const liveText = (range) => { const fragment = range.cloneContents(); fragment.querySelectorAll('del').forEach((del) => del.remove()); return fragment.textContent; };
  const beforeInput = (event) => {
    const type = event.inputType;
    if (type === 'insertCompositionText') return;
    event.preventDefault();
    if (view() !== 'all') return;
    if (type === 'historyUndo') return undo();
    if (type === 'historyRedo') return redo();
    let range = selRange(), text = '', backward = false;
    if (!range) return;
    if (/^insert(Text|Paragraph|LineBreak|FromPaste|FromYank|FromPasteAsQuotation|ReplacementText)$/.test(type)) {
      text = /Paragraph|LineBreak/.test(type) ? '\n' : event.data ?? event.dataTransfer?.getData('text/plain') ?? '';
      text = text.replace(/\r\n?/g, '\n');
      if (type === 'insertReplacementText' && event.getTargetRanges?.()[0]) range = toRange(event.getTargetRanges()[0]);
      if (!text) return;
    } else if (type.startsWith('delete')) {
      backward = /Backward/.test(type);
      if (range.collapsed) {
        const targetRange = event.getTargetRanges?.()[0];
        range = /^delete(Content|Word)(Backward|Forward)$/.test(type)
          ? extend({ n: range.startContainer, o: range.startOffset }, backward ? -1 : 1, /Word/.test(type))
          : targetRange && toRange(targetRange);
        if (!range) return;
      }
    } else return;
    if (!(lastEnd && range.collapsed && range.startContainer === lastEnd.n && range.startOffset === lastEnd.o)) resetKind();
    checkpoint(type === 'insertText' ? 'type' : type === 'deleteContentBackward' ? 'back' : type === 'deleteContentForward' ? 'fwd' : 'op');
    apply(range, text, backward);
  };
  const copy = (event) => { const range = selRange(); if (range && !range.collapsed) { event.clipboardData.setData('text/plain', liveText(range)); event.preventDefault(); } };
  const cut = (event) => {
    const range = selRange(); if (!range || range.collapsed || view() !== 'all') return event.preventDefault();
    event.clipboardData.setData('text/plain', liveText(range)); event.preventDefault();
    checkpoint('op'); apply(range, '', false);
  };
  const prevent = (event) => event.preventDefault();
  doc.addEventListener('beforeinput', beforeInput, { signal }); doc.addEventListener('copy', copy, { signal });
  doc.addEventListener('cut', cut, { signal }); doc.addEventListener('drop', prevent, { signal }); doc.addEventListener('dragstart', prevent, { signal });
  function strike() {
    const range = selRange() ?? getLastRange();
    if (view() !== 'all' || !range || range.collapsed) return toast('Select some text to strike');
    if (!unitsIn(range).length) return toast('Nothing left to strike there');
    checkpoint('op'); resetKind(); apply(range, '', false);
  }
  return { selRange, unitsIn, liveText, strike };
}

function mountChangeList(root, doc, chgs, margin, { comments, history, markdown, rngs, removeComment, reject, setHot, threadIsOpen, reopen, noting, drafts, mod, alt }) {
  let resolvedOpen = false;
  function renderResolved() {
    const resolved = history().filter((item) => !threadIsOpen(item));
    if (!resolved.length) return;
    const li = document.createElement('li'), details = document.createElement('details'), summary = document.createElement('summary');
    li.className = 'rs'; details.open = resolvedOpen; details.ontoggle = () => { resolvedOpen = details.open; };
    summary.textContent = `Resolved (${resolved.length})`; details.append(summary);
    for (const item of resolved) {
      const row = document.createElement('div'); row.className = 'rh';
      row.innerHTML = '<span class="k"><span></span><span></span></span><span class="q"></span><span class="t"></span><div class="act"><button type="button" class="rr" data-tip="Reopen this comment as-is">Restore</button><button type="button" class="rn" data-tip="Reopen with a new note">Add note</button></div>';
      const [round, replies] = row.querySelectorAll('.k span');
      round.textContent = 'Round ' + item.round;
      replies.textContent = (item.replies.length ? item.replies.length + ' repl' + (item.replies.length > 1 ? 'ies' : 'y') + ' · ' : '') + (item.pos ? '' : 'unanchored');
      row.querySelector('.q').textContent = '“' + anchorOf(item).quote.replace(/\s+/g, ' ') + '”';
      row.querySelector('.t').textContent = item.text;
      row.onmouseenter = () => setHot(item.pos ? { start: item.pos.start, end: item.pos.end } : null);
      row.onmouseleave = () => setHot(null);
      row.onclick = () => item.pos && offsetsToRanges(doc, item.pos.start, item.pos.end)[0]?.startContainer.parentElement.scrollIntoView({ block: 'center', behavior: 'smooth' });
      row.querySelector('.rr').onclick = (event) => { event.stopPropagation(); reopen(item); };
      row.querySelector('.rn').onclick = (event) => { event.stopPropagation(); noting.has(item.id) ? noting.delete(item.id) : noting.add(item.id); render(); };
      if (noting.has(item.id)) {
        const textarea = document.createElement('textarea'), go = document.createElement('button');
        textarea.placeholder = 'New note on this thread…'; textarea.setAttribute('aria-label', 'Add note to resolved comment'); textarea.value = drafts.get(item.id) ?? '';
        textarea.oninput = () => drafts.set(item.id, textarea.value);
        textarea.onclick = (event) => event.stopPropagation();
        textarea.onkeydown = (event) => { if ((event.metaKey || event.ctrlKey) && event.key === 'Enter' && textarea.value.trim()) { event.preventDefault(); event.stopPropagation(); reopen(item, textarea.value.trim()); } };
        go.type = 'button'; go.textContent = 'Reopen with note'; go.className = 'go'; go.dataset.tip = `Reopen with your note — ${mod}↵`;
        go.onclick = (event) => { event.stopPropagation(); if (textarea.value.trim()) reopen(item, textarea.value.trim()); else textarea.focus(); };
        row.append(textarea, go); setTimeout(() => textarea.focus(), 0);
      }
      details.append(row);
    }
    li.append(details); chgs.append(li);
  }
  function render() {
    const groups = [];
    for (const element of doc.querySelectorAll('ins,del')) {
      const group = groups.at(-1);
      let join = group && group.tag === element.tagName;
      if (join) { const range = document.createRange(); range.setStartAfter(group.els.at(-1)); range.setEndBefore(element); join = !range.cloneContents().querySelector('[data-s]'); }
      if (join) group.els.push(element); else groups.push({ tag: element.tagName, els: [element] });
    }
    const items = groups.map((group) => ({ node: group.els[0], group }));
    for (const comment of comments()) items.push({ node: rngs(comment)[0]?.startContainer, comment });
    items.sort((a, b) => (!a.node || !b.node ? 0 : a.node.compareDocumentPosition(b.node) & Node.DOCUMENT_POSITION_FOLLOWING ? -1 : 1));
    const count = root.querySelector('.count');
    count.textContent = `${items.length} change${items.length === 1 ? '' : 's'}`;
    root.querySelector('.n').textContent = items.length || '';
    chgs.replaceChildren();
    if (!items.length) {
      const li = document.createElement('li'); li.className = 'empty';
      li.textContent = `Nothing changed yet. Click into the page and type or delete: it is tracked. Select text and press ${mod}${alt}M to comment, ${mod}⇧X to strike.`;
      chgs.append(li);
    }
    for (const { group, comment } of items) {
      const li = document.createElement('li'), kind = comment ? 'c' : group.tag === 'INS' ? 'i' : 'd';
      const label = comment?.hist ? 'Reopened' : { c: 'Comment', i: 'Inserted', d: 'Deleted' }[kind];
      const text = comment ? comment.text || (comment.hist ? comment.hist.text : '(empty)') : group.els.map((element) => element.textContent).join('').replace(/\n/g, '↵ ');
      li.className = 'chg ' + kind;
      li.innerHTML = '<span class="k"></span><button type="button"></button><span class="t"></span>' + (comment ? '<span class="q"></span>' : '');
      li.querySelector('.k').textContent = label;
      li.querySelector('button').textContent = comment ? (comment.hist ? 'Resolve' : 'Delete') : 'Reject';
      li.querySelector('button').dataset.tip = comment ? (comment.hist ? 'Resolve this note (not sent)' : 'Delete this comment') : 'Reject this change, restore the original';
      li.querySelector('.t').textContent = text;
      if (comment) li.querySelector('.q').textContent = '“' + (comment.hist ? anchorOf(comment.hist).quote : markdown().slice(comment.start, comment.end)).replace(/\s+/g, ' ') + '”';
      li.querySelector('button').onclick = (event) => { event.stopPropagation(); comment ? removeComment(comment.id, true) : reject(group); };
      li.onmouseenter = () => setHot(comment ?? null, group ? group.els : []);
      li.onmouseleave = () => setHot(null);
      li.onclick = () => {
        if (comment) margin.querySelector(`[data-id="${comment.id}"] textarea`)?.focus();
        (group?.els[0] ?? rngs(comment)[0]?.startContainer.parentElement)?.scrollIntoView({ block: 'center', behavior: 'smooth' });
      };
      chgs.append(li);
    }
    renderResolved();
  }
  return { render };
}

function mountCommentLayout(doc, margin, svg, stage, { comments, view, rngs, findComment, makeBalloon }) {
  function syncBalloons() {
    const have = new Map([...margin.querySelectorAll('.balloon')].map((balloon) => [+balloon.dataset.id, balloon]));
    for (const [id, balloon] of have) if (!findComment(id)) balloon.remove();
    for (const comment of comments()) if (!have.has(comment.id)) { const balloon = makeBalloon(comment); margin.append(balloon); balloon.grow(); }
    for (const balloon of margin.querySelectorAll('.balloon')) balloon.grow();
  }
  function layout() {
    svg.replaceChildren();
    if (view() !== 'all' || !matchMedia('(min-width:900px)').matches) {
      margin.style.height = ''; for (const balloon of margin.children) balloon.style.top = ''; return;
    }
    const base = stage.getBoundingClientRect(), marginRect = margin.getBoundingClientRect(), paper = doc.getBoundingClientRect();
    let y = 0, paths = '';
    const items = comments().map((comment) => ({ comment, rect: rngs(comment)[0]?.getClientRects()[0] })).filter((item) => item.rect)
      .sort((a, b) => a.rect.top - b.rect.top);
    for (const { comment, rect } of items) {
      const balloon = margin.querySelector(`[data-id="${comment.id}"]`); if (!balloon) continue;
      const top = Math.max(rect.top - marginRect.top - 4, y);
      balloon.style.top = top + 'px'; y = top + balloon.offsetHeight + 10;
      const x1 = rect.right - base.left, y1 = rect.top + rect.height / 2 - base.top, xm = paper.right - base.left, x2 = marginRect.left - base.left, y2 = top + (marginRect.top - base.top) + 16;
      paths += `<path d="M${x1} ${y1}H${xm + 4}L${x2} ${y2}"/>`;
    }
    for (const comment of comments()) {
      if (items.some((item) => item.comment === comment)) continue;
      const balloon = margin.querySelector(`[data-id="${comment.id}"]`); if (!balloon) continue;
      balloon.style.top = y + 'px'; y += balloon.offsetHeight + 10;
    }
    margin.style.height = y + 'px'; svg.innerHTML = paths;
  }
  return { syncBalloons, layout };
}

function surfaceReview(markdown, doc, comments, overallNote, responseIds) {
  const segments = domSegments(doc);
  const submittedComments = comments.filter((comment) => comment.hist || comment.start != null && comment.text.trim()).map((comment) => comment.hist
    ? { ...(comment.start == null ? {} : { start: comment.start, end: comment.end }), threadId: comment.hist.id,
      anchor: anchorOf(comment.hist), reopened: true, text: reopenedText(comment.hist, comment.text) }
    : { start: comment.start, end: comment.end, text: comment.text.trim() });
  const { redlines, note } = buildReview(markdown, segments, submittedComments, overallNote);
  return { redlines, note, segments, comments: submittedComments, overallNote,
    threads: comments.filter((comment) => comment.hist).map((comment) => ({ id: comment.hist.id, reply: comment.text.trim() })), responseIds };
}

function renderSources(root, sources, chosen) {
  const list = root.querySelector('.source-list');
  list.replaceChildren();
  for (let i = sources.length - 1; i >= 0; i--) {
    const response = sources[i];
    const label = document.createElement('label'), input = document.createElement('input');
    input.type = 'checkbox'; input.checked = chosen.has(response.id); input.dataset.responseIndex = i;
    label.append(input, document.createTextNode(`Response ${response.number}: ${response.text.slice(0, 100).replace(/\s+/g, ' ')}`));
    list.append(label);
  }
  root.querySelector('.sources').hidden = sources.length < 2;
}

const CSS_TEXT = `
.rl{--bar:3.4rem;--desk:oklch(.905 .014 82);--paper:oklch(.996 .004 90);--ink:oklch(.25 .02 265);--mute:oklch(.5 .02 265);
 --line:oklch(.86 .012 82);--chrome:oklch(.985 .007 88);--ui:oklch(.42 .13 258);--ins:oklch(.5 .19 258);--del:oklch(.53 .21 25);
 --cmt:oklch(.97 .035 92);--cmt-line:oklch(.72 .13 82);
 font:15px/1.4 "Avenir Next","Segoe UI","Helvetica Neue",Arial,sans-serif;color:var(--ink);background:var(--desk);min-height:100vh;box-sizing:border-box}
.rl *{box-sizing:border-box}
.rl button{font:inherit;color:inherit;cursor:pointer}
.rl .bar{position:sticky;top:0;z-index:30;height:var(--bar);display:flex;align-items:center;gap:.9rem;padding:0 1rem;background:var(--chrome);border-bottom:1px solid var(--line)}
.rl .sources{position:relative;font-size:.8rem}.rl .sources summary{cursor:pointer;list-style:none;padding:.35rem .5rem;border:1px solid var(--line);border-radius:4px}.rl .sources summary::-webkit-details-marker{display:none}.rl .source-list{position:absolute;top:2rem;left:0;z-index:32;min-width:15rem;max-height:60vh;overflow:auto;background:var(--chrome);border:1px solid var(--line);box-shadow:0 8px 20px #0002;padding:.35rem}.rl .source-list label{display:flex;gap:.45rem;padding:.35rem;cursor:pointer}.rl .source-list label:hover{background:oklch(.95 .03 90)}
.rl .brand{font-weight:700;letter-spacing:-.01em;font-size:1.05rem;display:flex;align-items:center;gap:.45rem;margin-right:.4rem}
.rl .brand i{width:.55rem;height:1.1rem;border-radius:1px;background:var(--del);transform:skewX(-14deg)}
.rl .seg{display:inline-flex;border:1px solid var(--line);border-radius:6px;overflow:hidden;background:#fff}
.rl .seg button{border:0;background:none;padding:.38rem .75rem;font-size:.84rem;color:var(--mute)}
.rl .seg button[aria-pressed=true]{background:var(--ui);color:#fff}
.rl .sp{flex:1}
.rl .count{font-size:.84rem;color:var(--mute);font-variant-numeric:tabular-nums;white-space:nowrap}
.rl .btn{border:1px solid var(--line);background:#fff;border-radius:6px;padding:.4rem .8rem;font-size:.86rem;white-space:nowrap}
.rl .btn:hover{border-color:var(--mute)}
.rl .btn.ghost{background:none;border-color:transparent;color:var(--mute)}
.rl .btn.ghost:hover{color:var(--ink);background:oklch(0 0 0/.05)}
.rl .btn.go{background:var(--ui);border-color:var(--ui);color:#fff;font-weight:650;padding:.45rem 1.05rem;font-size:.92rem}
.rl .btn.go:hover{background:oklch(.36 .13 258)}
.rl kbd{font:inherit;font-size:.72rem;opacity:.65;margin-left:.4rem;letter-spacing:.02em}
.rl button:focus-visible,.rl textarea:focus-visible{outline:2px solid var(--ui);outline-offset:2px}
.rl .main{display:flex;align-items:flex-start}
.rl .desk{flex:1;min-width:0;padding:clamp(.75rem,3vw,2.2rem) clamp(.5rem,2vw,1.5rem) 8rem}
.rl .stage{position:relative;display:grid;grid-template-columns:minmax(0,43rem) 17rem;gap:1.4rem;justify-content:center;align-items:start}
.rl .doc{min-height:75vh;background:var(--paper);border:1px solid var(--line);box-shadow:0 1px 1px oklch(.3 .05 80/.06),0 18px 40px -22px oklch(.3 .05 80/.35);
 padding:clamp(1.4rem,5vw,4.2rem) clamp(1.2rem,5vw,4.4rem);outline:none;caret-color:var(--ins);
 font:1.0625rem/1.68 Charter,"Iowan Old Style","Palatino Linotype",Palatino,Georgia,serif;overflow-wrap:anywhere}
.rl .doc>:first-child{margin-top:0}
.rl .doc h1,.rl .doc h2,.rl .doc h3,.rl .doc h4{line-height:1.2;margin:1.8em 0 .5em;font-weight:650;letter-spacing:-.01em}
.rl .doc h1{font-size:1.9rem}.rl .doc h2{font-size:1.45rem}.rl .doc h3{font-size:1.2rem}
.rl .doc p,.rl .doc ul,.rl .doc ol{margin:.85em 0}
.rl .doc code{font:.88em ui-monospace,Menlo,monospace;background:oklch(.95 .01 85);padding:.08em .3em;border-radius:3px}
.rl .doc pre{background:oklch(.96 .01 85);padding:.8rem 1rem;overflow:auto;border-radius:3px;line-height:1.5;margin:1em 0}
.rl .doc pre code{background:none;padding:0}
.rl .doc table{border-collapse:collapse;margin:1em 0}.rl .doc th,.rl .doc td{border:1px solid var(--line);padding:.35rem .7rem;text-align:left}
.rl .doc ins{color:var(--ins);text-decoration:underline;text-decoration-thickness:1.5px;text-underline-offset:3px;background:oklch(.5 .19 258/.06)}
.rl .doc del{color:var(--del);text-decoration:line-through;text-decoration-thickness:1.5px}
.rl .doc ins.nl{white-space:pre}.rl .doc ins.nl::before{content:"\\00b6";font-size:.8em;opacity:.7;text-decoration:none}.rl .doc ins.nl::after{content:"\\200b"}
.rl .doc .hot{background:oklch(.9 .12 90);outline:2px solid oklch(.9 .12 90);border-radius:2px}
.rl .doc :is(p,h1,h2,h3,h4,h5,h6,pre):has(ins,del){position:relative}
.rl .doc :is(p,h1,h2,h3,h4,h5,h6,pre):has(ins,del)::before{content:"";position:absolute;left:calc(-1*clamp(.7rem,2.6vw,2.4rem));top:.2em;bottom:.2em;width:2px;background:var(--del)}
.rl .doc ::selection{background:oklch(.85 .08 258/.55)}
::highlight(rl-comment){background:oklch(.93 .09 92/.75)}
::highlight(rl-hot){background:oklch(.86 .15 85)}
.rl .margin{position:relative;min-width:0}
.rl .balloon{position:absolute;left:0;right:0;background:var(--cmt);border:1px solid var(--cmt-line);border-radius:3px;padding:.35rem .6rem .45rem;transition:top .2s cubic-bezier(.22,1,.36,1)}
.rl .balloon.on,.rl .balloon.hot{border-color:oklch(.55 .15 75);box-shadow:0 6px 18px -8px oklch(.4 .1 75/.5)}
.rl .balloon header{display:flex;justify-content:space-between;align-items:center;font-size:.68rem;font-weight:700;letter-spacing:.07em;text-transform:uppercase;color:oklch(.45 .08 75)}
.rl .balloon header button{border:0;background:none;font-size:.72rem;text-transform:none;letter-spacing:0;font-weight:500;color:var(--mute);padding:.1rem .2rem}
.rl .balloon header button:hover{color:var(--del)}
.rl .balloon textarea{display:block;width:100%;border:0;background:none;resize:none;font:inherit;font-size:.92rem;line-height:1.4;min-height:2.6em;padding:.15rem 0 0;color:var(--ink);overflow:hidden}
.rl .balloon textarea:focus-visible{outline:none}
.rl .lines{position:absolute;inset:0;width:100%;height:100%;pointer-events:none;overflow:visible;z-index:2}
.rl .lines path{fill:none;stroke:oklch(.55 .15 75);stroke-width:1.6;stroke-dasharray:.1 4.5;stroke-linecap:round}
.rl .pane{position:sticky;top:var(--bar);width:19.5rem;height:calc(100vh - var(--bar));display:flex;flex-direction:column;background:var(--chrome);border-left:1px solid var(--line);flex:none}
.rl .pane h2{margin:0;padding:.9rem 1rem .6rem;font-size:.72rem;letter-spacing:.09em;text-transform:uppercase;color:var(--mute);display:flex;justify-content:space-between}
.rl .chgs{flex:1;overflow:auto;list-style:none;margin:0;padding:0;border-top:1px solid var(--line)}
.rl .chg{padding:.6rem 1rem;border-bottom:1px solid var(--line);display:grid;grid-template-columns:1fr auto;gap:.15rem .5rem;cursor:pointer}
.rl .chg:hover{background:oklch(.95 .03 90)}
.rl .chg .k{font-size:.68rem;font-weight:700;letter-spacing:.07em;text-transform:uppercase}
.rl .chg.i .k{color:var(--ins)}.rl .chg.d .k{color:var(--del)}.rl .chg.c .k{color:oklch(.5 .12 75)}
.rl .chg .t{grid-column:1/-1;font:.92rem/1.4 Charter,"Iowan Old Style",Georgia,serif;overflow-wrap:anywhere;display:-webkit-box;-webkit-line-clamp:3;-webkit-box-orient:vertical;overflow:hidden}
.rl .chg.d .t{text-decoration:line-through;text-decoration-color:var(--del)}
.rl .chg .q{grid-column:1/-1;font-size:.78rem;color:var(--mute);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.rl .chg button{border:0;background:none;font-size:.78rem;color:var(--mute);padding:0 .2rem}.rl .chg button:hover{color:var(--del);text-decoration:underline}
.rl .balloon .earlier{font-size:.78rem;line-height:1.35;color:var(--mute);margin:.25rem 0 .1rem;border-left:2px solid var(--cmt-line);padding-left:.45rem;overflow-wrap:anywhere}
.rl .rs{border-bottom:1px solid var(--line);background:oklch(.962 .006 88)}
.rl .rs summary{cursor:pointer;padding:.65rem 1rem;font-size:.72rem;font-weight:700;letter-spacing:.09em;text-transform:uppercase;color:var(--mute);list-style:none;display:flex;justify-content:space-between}
.rl .rs summary::-webkit-details-marker{display:none}
.rl .rs summary::after{content:"\\25B8"}.rl .rs[open] summary::after{content:"\\25BE"}
.rl .rh{padding:.5rem 1rem .6rem;border-top:1px solid var(--line);color:var(--mute);display:grid;gap:.15rem;cursor:default}
.rl .rh:hover{background:oklch(.94 .02 90)}
.rl .rh .k{font-size:.66rem;font-weight:700;letter-spacing:.07em;text-transform:uppercase;display:flex;justify-content:space-between}
.rl .rh .q{font-size:.76rem;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.rl .rh .t{font:.88rem/1.4 Charter,"Iowan Old Style",Georgia,serif;overflow-wrap:anywhere;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden}
.rl .rh .act{display:flex;gap:.8rem;margin-top:.2rem}
.rl .rh .act button{border:0;background:none;font-size:.78rem;color:var(--ui);padding:0}.rl .rh .act button:hover{text-decoration:underline}
.rl .rh .go{justify-self:start;margin-top:.3rem;border:1px solid var(--ui);background:var(--ui);color:#fff;border-radius:5px;padding:.3rem .7rem;font-size:.8rem}
.rl .rh textarea{width:100%;min-height:3.2rem;resize:vertical;font:inherit;font-size:.88rem;border:1px solid var(--line);border-radius:4px;padding:.4rem;background:#fff;color:var(--ink);margin-top:.2rem}
.rl .empty{padding:1rem;color:var(--mute);font-size:.88rem;line-height:1.5}
.rl .note{border-top:1px solid var(--line);padding:.7rem 1rem 1rem}
.rl .note label{display:block;font-size:.72rem;letter-spacing:.09em;text-transform:uppercase;color:var(--mute);margin-bottom:.35rem}
.rl .note textarea{width:100%;min-height:5.5rem;resize:vertical;font:inherit;font-size:.92rem;border:1px solid var(--line);border-radius:4px;padding:.5rem;background:#fff}
.rl .toast{position:fixed;left:50%;bottom:1.5rem;transform:translateX(-50%);background:var(--ink);color:#fff;padding:.55rem .9rem;border-radius:5px;font-size:.88rem;z-index:50}
.rl[data-view=final] .doc del,.rl[data-view=final] .balloon,.rl[data-view=final] .lines{display:none}
.rl[data-view=final] .doc ins{color:inherit;text-decoration:none;background:none}
.rl[data-view=final] .doc :is(p,h1,h2,h3,h4,h5,h6,pre)::before{display:none}
@media(max-width:1279px){.rl .pane{position:fixed;right:0;top:var(--bar);height:auto;bottom:0;z-index:25;max-width:100%;box-shadow:-18px 0 30px -24px oklch(.3 .05 80/.5);transition:transform .25s cubic-bezier(.22,1,.36,1)}
 .rl .pane[data-open="0"]{transform:translateX(105%)}}
@media(min-width:1280px){.rl .pane[data-open="0"]{display:none}}
@media(max-width:899px){.rl .stage{grid-template-columns:minmax(0,1fr)}.rl .balloon{position:static;margin-top:.6rem}.rl .lines{display:none}
 .rl .bar{height:auto;min-height:var(--bar);flex-wrap:wrap;gap:.35rem;padding:.35rem .5rem;overflow-x:hidden}.rl .bar .sp{display:none}.rl .brand span,.rl kbd,.rl .count{display:none}.rl .bar .btn{padding:.4rem .55rem}.rl .doc{width:100%;min-width:0}.rl .pane{top:0}}
.rl .bubble,.rl .tip{position:fixed;z-index:40;left:0;top:0;background:var(--ink);color:#fff;border-radius:6px;opacity:0;visibility:hidden;pointer-events:none;
 transform:translateY(var(--dy,4px));transition:opacity .16s cubic-bezier(.165,.84,.44,1),transform .16s cubic-bezier(.165,.84,.44,1),visibility 0s .16s}
.rl .bubble.on,.rl .tip.on{opacity:1;visibility:visible;transform:none;transition-delay:0s}
.rl .bubble{display:flex;gap:1px;padding:3px;box-shadow:0 8px 22px -8px oklch(.2 .03 265/.6)}
.rl .bubble.on{pointer-events:auto}.rl .bubble[data-side=below]{--dy:-4px}
.rl .bubble button{display:flex;align-items:center;gap:.35rem;border:0;background:none;color:#fff;border-radius:4px;padding:.32rem .6rem;font-size:.82rem}
.rl .bubble button:hover{background:oklch(1 0 0/.14)}.rl .bubble button[aria-disabled=true]{opacity:.4;cursor:default}.rl .bubble button[aria-disabled=true]:hover{background:none}
.rl .bubble svg{width:14px;height:14px;fill:none;stroke:currentColor;stroke-width:1.7;stroke-linecap:round;stroke-linejoin:round}
.rl .tip{z-index:60;padding:.3rem .5rem;font-size:.78rem;line-height:1.3;white-space:nowrap;max-width:20rem}
.rl .tip kbd{opacity:.7;margin-left:.5rem;font-size:.74rem}
@media(prefers-reduced-motion:reduce){.rl *{transition:none!important}}
`;

export function mount(el, { markdown, history = [], responses = [], selectedResponseIds, onSubmit, onCancel, onShare }) {
  let disposed = false;
  const listenerController = new AbortController(), signal = listenerController.signal;
  const listenGlobal = (target, type, fn, options = {}) => target.addEventListener(type, fn, { ...options, signal });
  const highlightNames = ['rl-comment', 'rl-hot'];
  const highlightRegistry = globalThis.CSS?.highlights;
  const priorHighlights = new Map(highlightNames.map((name) => [name, highlightRegistry?.get(name)]));
  const ownHighlights = new Map();
  const setHighlight = (name, highlight) => {
    if (!highlightRegistry) return;
    ownHighlights.set(name, highlight);
    highlightRegistry.set(name, highlight);
  };
  const mod = /Mac|iPhone|iPad/.test(navigator.platform) ? '⌘' : 'Ctrl+';
  const alt = /Mac/.test(navigator.platform) ? '⌥' : 'Alt+';
  const shareButton = onShare ? '<button class="btn share" data-tip="Share the Payload with another app">Share Payload…</button>' : '';
  el.innerHTML = `<div class="rl" data-view="all"><style>${CSS_TEXT}</style>
    <div class="bar"><div class="brand"><i></i><span>Redline</span></div>
      <div class="seg" role="group" aria-label="Markup view"><button data-v="all" aria-pressed="true" data-tip="Show tracked changes and comments">All Markup</button><button data-v="final" aria-pressed="false" data-tip="Preview the text with all changes applied">No Markup</button></div>
      <button class="btn cm" data-tip="Comment on selection — ${mod}${alt}M">Comment<kbd>${mod}${alt}M</kbd></button>
      <button class="btn st" data-tip="Strike through — ${mod}⇧X">Strike<kbd>${mod}⇧X</kbd></button>
      <details class="sources"><summary>Responses</summary><div class="source-list"></div></details><span class="sp"></span><span class="count"></span>
      <button class="btn ghost tg" data-tip="Show or hide the Changes pane">Changes</button><button class="btn ghost cancel" data-tip="Discard this review and close">Cancel</button>
      ${shareButton}<button class="btn go send" data-tip="Send review to the agent — ${mod}↵">Send review<kbd>${mod}↵</kbd></button></div>
    <div class="main"><div class="desk"><div class="stage">
      <div class="doc" contenteditable="true" spellcheck="false" role="textbox" aria-multiline="true" aria-label="Document, track changes on"></div>
      <div class="margin"></div><svg class="lines"></svg></div></div>
      <div class="bubble" role="toolbar" aria-label="Selection actions">
        <button type="button" tabindex="-1" class="bst" data-tip="Strike through — ${mod}⇧X"><svg viewBox="0 0 16 16"><path d="M2 8h12M10.5 4.5C10 3.3 9 3 8 3 6.5 3 5.5 3.8 5.5 4.8M5.5 11.2C6 12.4 7 13 8.2 13c1.5 0 2.5-.8 2.5-1.8"/></svg>Strike</button>
        <button type="button" tabindex="-1" class="bcm" data-tip="Comment on selection — ${mod}${alt}M"><svg viewBox="0 0 16 16"><path d="M2.5 3.5h11v7h-6l-3 2.5v-2.5h-2z"/></svg>Comment</button>
        <button type="button" tabindex="-1" class="brp" data-tip="Keep selection, then type to replace it"><svg viewBox="0 0 16 16"><path d="M3 11.5l.5-2.5 6.5-6.5 2 2-6.5 6.5zM9 3.5l2 2M8 14h5"/></svg>Replace</button></div>
      <div class="tip" id="rl-tip" role="tooltip"></div>
      <aside class="pane"><h2><span>Changes</span><span class="n"></span></h2><ol class="chgs"></ol>
        <div class="note"><label for="rl-note">Overall note</label><textarea id="rl-note" placeholder="Anything general for the agent…"></textarea></div></aside></div></div>`;
  const $ = (c) => el.querySelector(c);
  const root = $('.rl'), doc = $('.doc'), margin = $('.margin'), svg = $('.lines'), stage = $('.stage'), pane = $('.pane'), chgs = $('.chgs');
  const sources = responses.slice();
  const chosen = new Set(selectedResponseIds ?? (sources.length ? [sources.at(-1).id] : []));
  const compose = () => selectDraft(sources, [...chosen]);
  const setChosen = (ids) => {
    chosen.clear();
    ids.forEach((id) => chosen.add(id));
  };
  let activeDraft = sources.length ? compose() : null;
  let responseIds = activeDraft?.sections.map((s) => s.id) ?? [];
  if (activeDraft) markdown = activeDraft.markdown;
  renderSources(root, sources, chosen);
  const sourceNodes = new Map();
  if (activeDraft) renderDraft(doc, activeDraft, sourceNodes); else doc.innerHTML = render(markdown);
  const stashedComments = new Map();
  let hist = anchorHistory(history, markdown);
  const noting = new Set(), drafts = new Map();
  let comments = [], seq = 0, view = 'all', hotEls = [], lastRange = null;
  pane.dataset.open = innerWidth >= 1280 ? '1' : '0';

  // ---------- history ----------
  const past = [], redo = [];
  let lastKind = '', lastT = 0;
  const pathOf = (n) => { const p = []; for (; n && n !== doc; n = n.parentNode) p.unshift([...n.parentNode.childNodes].indexOf(n)); return p; };
  const nodeAt = (p) => p.reduce((n, i) => n?.childNodes[i], doc);
  const snap = () => {
    const r = getSelection().rangeCount && getSelection().getRangeAt(0);
    return { html: doc.innerHTML, comments: comments.map((c) => ({ ...c })), caret: r && doc.contains(r.startContainer) ? { p: pathOf(r.startContainer), o: r.startOffset } : null };
  };
  const checkpoint = (kind) => {
    const now = Date.now();
    if (kind !== 'op' && kind === lastKind && now - lastT < 1200) { lastT = now; return; }
    past.push(snap()); if (past.length > 300) past.shift();
    redo.length = 0; lastKind = kind; lastT = now;
  };
  const restore = (s) => {
    doc.innerHTML = s.html;
    sourceNodes.clear();
    for (const node of doc.children) if (node.dataset.response) sourceNodes.set(node.dataset.response, node);
    const cur = new Map(comments.map((c) => [c.id, c.text]));
    comments = s.comments.map((c) => ({ ...c, text: cur.get(c.id) ?? c.text })); // never rewind comment text
    const n = s.caret && nodeAt(s.caret.p);
    if (n) try { setCaret({ n, o: s.caret.o }); } catch {}
    lastKind = ''; refresh(true);
  };
  const undo = () => { if (!past.length) return; redo.push(snap()); restore(past.pop()); };
  const redoFn = () => { if (!redo.length) return; past.push(snap()); restore(redo.pop()); };

  const toast = (msg) => {
    const t = document.createElement('div'); t.className = 'toast'; t.textContent = msg; root.append(t); setTimeout(() => t.remove(), 2200);
  };
  const editor = mountTrackedEditor(doc, {
    view: () => view, checkpoint, resetKind: () => { lastKind = ''; }, undo, redo: redoFn,
    getLastRange: () => lastRange, refresh, toast,
  }, signal);
  const { selRange, unitsIn, strike } = editor;
  listenGlobal(doc, 'selectionchange', () => { const range = selRange(); if (range) lastRange = range.cloneRange(); });

  // ---------- comments ----------
  function addComment() {
    const sr = selRange() ?? lastRange, o = sr && selectionOffsets(sr, doc);
    if (!o) return toast('Select some of the original text first');
    checkpoint('op');
    const c = { id: ++seq, start: o[0], end: o[1], text: '' };
    comments.push(c); refresh(true);
    margin.querySelector(`[data-id="${c.id}"] textarea`)?.focus();
  }
  const rngs = (c) => (c?.start == null ? [] : offsetsToRanges(doc, c.start, c.end));
  const cget = (id) => comments.find((c) => c.id === id);
  function makeBalloon(c) {
    const b = document.createElement('div'); b.className = 'balloon'; b.dataset.id = c.id;
    b.innerHTML = '<header><span></span><button type="button"></button></header><div class="earlier" hidden></div><textarea rows="1" aria-label="Comment"></textarea>';
    const ta = b.querySelector('textarea'); ta.value = c.text;
    b.querySelector('header span').textContent = c.hist ? 'Reopened' + (c.start == null ? ' · unanchored' : '') : 'Comment';
    b.querySelector('header button').textContent = c.hist ? 'Resolve' : 'Delete';
    b.querySelector('header button').dataset.tip = c.hist ? 'Resolve this note (not sent)' : 'Delete this comment';
    ta.placeholder = c.hist ? 'Add a note (optional)…' : 'Write a comment…';
    if (c.hist) { const e = b.querySelector('.earlier'); e.hidden = false; e.textContent = [c.hist.text, ...c.hist.replies].join(' → '); }
    const grow = () => { ta.style.height = 'auto'; ta.style.height = ta.scrollHeight + 'px'; };
    ta.oninput = () => { const x = cget(c.id); if (x) x.text = ta.value; grow(); layout(); renderPane(); };
    ta.onfocus = () => { b.classList.add('on'); setHot(cget(c.id)); };
    ta.onblur = () => { b.classList.remove('on'); setHot(null); if (!ta.value.trim() && cget(c.id) && !c.hist) removeComment(c.id, false); };
    ta.onkeydown = (e) => { if (e.key === 'Escape') ta.blur(); };
    b.querySelector('button').onmousedown = (e) => e.preventDefault();
    b.querySelector('button').onclick = () => removeComment(c.id, true);
    b.grow = grow;
    return b;
  }
  function removeComment(id, track) {
    if (track) checkpoint('op');
    stashedComments.delete(id);
    comments = comments.filter((c) => c.id !== id); refresh(true);
  }
  const { syncBalloons, layout } = mountCommentLayout(doc, margin, svg, stage, {
    comments: () => comments, view: () => view, rngs, findComment: cget, makeBalloon,
  });

  // ---------- change list ----------
  function setHot(c, els = []) {
    hotEls.forEach((x) => x.classList.remove('hot')); hotEls = els; els.forEach((x) => x.classList.add('hot'));
    margin.querySelectorAll('.balloon.hot').forEach((b) => b.classList.remove('hot'));
    if (c) margin.querySelector(`[data-id="${c.id}"]`)?.classList.add('hot');
    if (highlightRegistry) setHighlight('rl-hot', new Highlight(...(c ? rngs(c) : [])));
  }
  function reject(g) {
    checkpoint('op');
    for (const e of g.els) { if (g.tag === 'DEL') e.replaceWith(...e.childNodes); else e.remove(); }
    refresh(true);
  }
  function reopen(h, reply = '') {
    if (threadIsOpen(h)) return;
    checkpoint('op'); noting.delete(h.id); drafts.delete(h.id);
    const c = { id: ++seq, start: h.pos?.start ?? null, end: h.pos?.end ?? null, text: reply, hist: h };
    comments.push(c); refresh(true);
    margin.querySelector(`[data-id="${c.id}"] textarea`)?.focus();
  }
  function threadIsOpen(h) {
    return comments.some((c) => c.hist?.id === h.id) ||
      [...stashedComments.values()].some(({ comment }) => comment.hist?.id === h.id);
  }
  const { render: renderPane } = mountChangeList(root, doc, chgs, margin, {
    comments: () => comments, history: () => hist, markdown: () => markdown, rngs,
    removeComment, reject, setHot, threadIsOpen, reopen, noting, drafts, mod, alt,
  });
  function highlights() {
    if (!highlightRegistry) return;
    setHighlight('rl-comment', new Highlight(...(view === 'all' ? comments.flatMap((c) => rngs(c)) : [])));
  }
  function refresh(balloons) {
    if (balloons) syncBalloons();
    tipHide(); renderPane(); highlights(); layout();
  }

  function rebuildDraft() {
    const previous = activeDraft, next = compose();
    comments = comments.flatMap((comment) => {
      const mapped = remapComment(comment, previous.sections, next.sections);
      if (mapped.status === 'hidden') { stashedComments.set(comment.id, mapped.saved); return []; }
      return [mapped.comment];
    });
    for (const [id, saved] of stashedComments) {
      const start = next.sections.find((section) => section.id === saved.startId);
      const end = next.sections.find((section) => section.id === saved.endId);
      if (start && end) {
        comments.push({ ...saved.comment, start: start.start + saved.startOffset, end: end.start + saved.endOffset });
        stashedComments.delete(id);
      }
    }
    activeDraft = next; markdown = next.markdown;
    responseIds = next.sections.map((section) => section.id);
    setHot(null); lastRange = null;
    renderDraft(doc, next, sourceNodes);
    past.length = redo.length = 0; lastKind = '';
    hist = anchorHistory(history, markdown);
    refresh(true);
  }
  $('.source-list').addEventListener('change', () => {
    const checked = [...$('.source-list').querySelectorAll('input:checked')];
    if (!checked.length) { checked.push($('.source-list input')); checked[0].checked = true; }
    setChosen(checked.map((input) => sources[Number(input.dataset.responseIndex)].id));
    rebuildDraft();
  }, { signal });

  const review = () => surfaceReview(markdown, doc, comments, $('#rl-note').value.trim(), responseIds);
  const send = () => onSubmit(review());
  wireReviewControls(root, doc, {
    send, cancel: () => onCancel?.(), share: onShare && (() => onShare(review())),
    togglePane: () => { pane.dataset.open = pane.dataset.open === '1' ? '0' : '1'; setTimeout(layout, 0); },
    addComment, strike, undo, redo: redoFn,
    setView: (next, button) => {
      view = next; root.dataset.view = view; doc.contentEditable = view === 'all';
      root.querySelectorAll('.seg button').forEach((x) => x.setAttribute('aria-pressed', x === button));
      highlights(); layout();
    },
  }, signal);
  // ---------- tooltips: any [data-tip] inside root ----------
  const tipHide = mountTooltips(root, $('.tip'), signal);
  const selectionBubble = mountSelectionBubble(root, doc, $('.bubble'), $('.bar'),
    { mod, selRange, unitsIn, strike, addComment, toast, tipHide }, signal);

  const resizeObserver = new ResizeObserver(() => { if (!disposed) layout(); });
  resizeObserver.observe(doc);
  listenGlobal(window, 'resize', layout);
  document.fonts?.ready.then(() => { if (!disposed) layout(); });
  refresh(true);
  doc.focus({ preventScroll: true });
  const dispose = () => {
    if (disposed) return;
    disposed = true;
    listenerController.abort();
    resizeObserver.disconnect();
    selectionBubble.dispose();
    if (highlightRegistry) for (const [name, highlight] of ownHighlights)
      if (highlightRegistry.get(name) === highlight) {
        const prior = priorHighlights.get(name);
        prior ? highlightRegistry.set(name, prior) : highlightRegistry.delete(name);
      }
  };
  const addResponse = (text) => {
    if (disposed || typeof text !== 'string' || !text.trim()) return sources.slice();
    const response = responseFromText(text, sources.length);
    while (sources.some(({ id }) => id === response.id)) response.id++;
    sources.push(response);
    setChosen([...chosen, response.id]);
    renderSources(root, sources, chosen);
    rebuildDraft();
    return sources.slice();
  };
  return { dispose, addResponse };
}
