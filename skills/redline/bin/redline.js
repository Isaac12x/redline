#!/usr/bin/env node

// bin/redline.js
import { accessSync, constants, mkdirSync as mkdirSync3, chmodSync as chmodSync2, rmSync as rmSync2, statSync as statSync2 } from "node:fs";
import { spawn as spawn2 } from "node:child_process";
import { randomUUID } from "node:crypto";
import { resolve as resolve3, dirname as dirname2 } from "node:path";
import { fileURLToPath } from "node:url";

// src/qr.js
var SPECS = [
  [4, 100, 20, 1, 80],
  [6, 172, 18, 2, 136],
  [11, 404, 20, 4, 324]
];
var ALIGN = { 4: [6, 26], 6: [6, 34], 11: [6, 30, 54] };
function bits(value, count) {
  return Array.from({ length: count }, (_, i) => value >>> count - i - 1 & 1);
}
function multiply(x, y) {
  let z = 0;
  for (; y; y >>>= 1) {
    if (y & 1) z ^= x;
    x <<= 1;
    if (x & 256) x ^= 285;
  }
  return z;
}
function remainder(data, count) {
  let poly = [1];
  for (let i = 0, root = 1; i < count; i++, root = multiply(root, 2)) {
    const next = Array(poly.length + 1).fill(0);
    poly.forEach((v, j) => {
      next[j] ^= v;
      next[j + 1] ^= multiply(v, root);
    });
    poly = next;
  }
  const out = Array(count).fill(0);
  for (const byte of data) {
    const factor = byte ^ out.shift();
    out.push(0);
    for (let i = 0; i < count; i++) out[i] ^= multiply(poly[i + 1], factor);
  }
  return out;
}
function encode(url) {
  const bytes = [...new TextEncoder().encode(url)];
  const spec = SPECS.find(([version2, , , , dataCount2]) => 4 + (version2 < 10 ? 8 : 16) + bytes.length * 8 <= dataCount2 * 8);
  if (!spec) return null;
  const [version, total, eccCount, blockCount, dataCount] = spec;
  const payload = [...bits(4, 4), ...bits(bytes.length, version < 10 ? 8 : 16)];
  for (const byte of bytes) payload.push(...bits(byte, 8));
  payload.push(...Array(Math.min(4, dataCount * 8 - payload.length)).fill(0));
  while (payload.length % 8) payload.push(0);
  const data = [];
  for (let i = 0; i < payload.length; i += 8) data.push(payload.slice(i, i + 8).reduce((n, b) => n * 2 + b, 0));
  for (let pad = 236; data.length < dataCount; pad ^= 236 ^ 17) data.push(pad);
  const dataPerBlock = dataCount / blockCount;
  const blocks = Array.from({ length: blockCount }, (_, i) => data.slice(i * dataPerBlock, (i + 1) * dataPerBlock));
  const ecc = blocks.map((block) => remainder(block, eccCount));
  const codewords = [];
  for (let i = 0; i < dataPerBlock; i++) for (const block of blocks) codewords.push(block[i]);
  for (let i = 0; i < eccCount; i++) for (const block of ecc) codewords.push(block[i]);
  if (codewords.length !== total) throw new Error("Invalid QR block table");
  const size = version * 4 + 17;
  const grid = Array.from({ length: size }, () => Array(size).fill(null));
  const set = (x, y, value) => {
    if (x >= 0 && y >= 0 && x < size && y < size) grid[y][x] = !!value;
  };
  const finder = (cx, cy) => {
    for (let dy = -1; dy <= 7; dy++) for (let dx = -1; dx <= 7; dx++) {
      const x = cx + dx, y = cy + dy;
      set(x, y, dx >= 0 && dx <= 6 && dy >= 0 && dy <= 6 && (dx === 0 || dx === 6 || dy === 0 || dy === 6 || dx >= 2 && dx <= 4 && dy >= 2 && dy <= 4));
    }
  };
  finder(0, 0);
  finder(size - 7, 0);
  finder(0, size - 7);
  for (const y of ALIGN[version]) for (const x of ALIGN[version]) {
    if (grid[y][x] !== null) continue;
    for (let dy = -2; dy <= 2; dy++) for (let dx = -2; dx <= 2; dx++)
      set(x + dx, y + dy, Math.max(Math.abs(dx), Math.abs(dy)) !== 1);
  }
  for (let i = 8; i < size - 8; i++) {
    if (grid[6][i] === null) set(i, 6, i % 2 === 0);
    if (grid[i][6] === null) set(6, i, i % 2 === 0);
  }
  const f = (i) => 30660 >>> i & 1;
  for (let i = 0; i <= 5; i++) set(8, i, f(i));
  set(8, 7, f(6));
  set(8, 8, f(7));
  set(7, 8, f(8));
  for (let i = 9; i < 15; i++) set(14 - i, 8, f(i));
  for (let i = 0; i < 8; i++) set(size - 1 - i, 8, f(i));
  for (let i = 8; i < 15; i++) set(8, size - 15 + i, f(i));
  set(8, size - 8, true);
  if (version === 11) {
    const info = 48118;
    for (let i = 0; i < 18; i++) {
      const bit = (info >>> i & 1) !== 0;
      const a = size - 11 + i % 3, b = Math.floor(i / 3);
      set(a, b, bit);
      set(b, a, bit);
    }
  }
  let bitIndex = 0, upward = true;
  for (let right = size - 1; right >= 1; right -= 2) {
    if (right === 6) right--;
    for (let vert = 0; vert < size; vert++) {
      const y = upward ? size - 1 - vert : vert;
      for (let j = 0; j < 2; j++) {
        const x = right - j;
        if (grid[y][x] !== null) continue;
        let dark = bitIndex < codewords.length * 8 && (codewords[bitIndex >>> 3] >>> 7 - (bitIndex & 7) & 1) !== 0;
        bitIndex++;
        if ((x + y) % 2 === 0) dark = !dark;
        grid[y][x] = dark;
      }
    }
    upward = !upward;
  }
  return grid;
}
function terminalQr(url) {
  const grid = encode(url);
  if (!grid) return "redline: QR unavailable: URL is too long for this QR encoder";
  const size = grid.length + 8;
  const chars = [" ", "\u2584", "\u2580", "\u2588"];
  const cell = (x, y) => x < 0 || y < 0 || x >= grid.length || y >= grid.length ? false : grid[y][x];
  return Array.from({ length: Math.ceil(size / 2) }, (_, row) => {
    const y = row * 2 - 4, out = [];
    for (let col = 0; col < size; col++) {
      const x = col - 4, a = cell(x, y), b = cell(x, y + 1);
      out.push(chars[(a ? 2 : 0) | (b ? 1 : 0)]);
    }
    return `\x1B[30;47m${out.join("")}\x1B[0m`;
  }).join("\n");
}
function printQr(url, bindAddress, stream = process.stderr) {
  if (bindAddress) stream.write(`${terminalQr(url)}
`);
}

// src/remote.js
import { networkInterfaces } from "node:os";
var bindAddressFromEnv = (env = process.env) => (env.REDLINE_BIND_ADDRESS ?? env.REDLINE_HOST)?.replace(/^\[(.*)\]$/, "$1");
function advertisedHost(bindAddress, interfaces = networkInterfaces()) {
  if (bindAddress !== "0.0.0.0" && bindAddress !== "::") return bindAddress || "127.0.0.1";
  const addresses = Object.values(interfaces).flat().filter((item) => item && !item.internal);
  const ipv4 = addresses.find(({ address, family }) => family === "IPv4" && !address.startsWith("169.254."));
  const ipv6 = addresses.find(({ address, family }) => family === "IPv6" && !/^fe[89ab][0-9a-f]:/i.test(address) && !address.includes("%"));
  if (bindAddress === "0.0.0.0") return ipv4?.address ?? null;
  return ipv4?.address ?? ipv6?.address ?? null;
}

// src/review-state.js
import { existsSync, mkdirSync, readFileSync, renameSync, rmSync, writeFileSync, chmodSync } from "node:fs";
import { randomBytes } from "node:crypto";
import { homedir } from "node:os";
import { dirname, join } from "node:path";
import { connect } from "node:net";
function reviewFiles(id, home2 = homedir()) {
  const base = join(home2, ".redline", "reviews", id);
  return { ready: base + ".ready", result: base + ".result" };
}
function readReviewState(path) {
  try {
    return JSON.parse(readFileSync(path, "utf8"));
  } catch (error) {
    if (error.code === "ENOENT") return null;
    throw error;
  }
}
function writeReviewState(path, value) {
  mkdirSync(dirname(path), { recursive: true, mode: 448 });
  chmodSync(dirname(path), 448);
  const tmp = `${path}.${randomBytes(8).toString("hex")}.tmp`;
  writeFileSync(tmp, JSON.stringify(value), { mode: 384 });
  renameSync(tmp, path);
}
function completeReview(files, result) {
  writeReviewState(files.result, result);
  rmSync(files.ready, { force: true });
}
var reviewServerIsAlive = (pid) => {
  try {
    process.kill(pid, 0);
    return true;
  } catch (error) {
    return error.code === "EPERM";
  }
};
function legacyServerStopped(url) {
  let target;
  try {
    target = new URL(url);
  } catch {
    return true;
  }
  return new Promise((resolve4) => {
    const socket = connect({ host: target.hostname.replace(/^\[|\]$/g, ""), port: target.port });
    const finish = (stopped) => {
      socket.destroy();
      resolve4(stopped);
    };
    socket.once("connect", () => finish(false));
    socket.once("error", (error) => finish(error.code === "ECONNREFUSED"));
    socket.setTimeout(250, () => finish(false));
  });
}
async function waitForReview(files, timeout) {
  const ready = readReviewState(files.ready);
  if (ready?.error) {
    rmSync(files.ready, { force: true });
    return { status: "completed", result: ready };
  }
  const started = Date.now();
  const legacyStopped = !ready?.pid && ready?.url && !existsSync(files.result) && await legacyServerStopped(ready.url);
  while (true) {
    const result = readReviewState(files.result);
    if (result) {
      if (ready) rmSync(files.ready, { force: true });
      return { status: "completed", result };
    }
    if (!ready) return { status: "missing" };
    if (legacyStopped || ready.pid && !reviewServerIsAlive(ready.pid) || !ready.pid && !ready.url) {
      const completed = readReviewState(files.result);
      rmSync(files.ready, { force: true });
      return completed ? { status: "completed", result: completed } : { status: "server-exited" };
    }
    const remaining = timeout - (Date.now() - started);
    if (remaining <= 0) return { status: "timed-out" };
    await new Promise((resolve4) => setTimeout(resolve4, Math.min(150, remaining)));
  }
}

// src/review-server.js
import { createServer } from "node:http";
import { readFileSync as readFileSync4 } from "node:fs";

// assets:assets
var m = { "review.html": `<!doctype html><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>Redline</title>
<style>body{margin:0;background:#e6e2d6;font:16px/1.5 "Avenir Next","Segoe UI",sans-serif}.done{display:grid;place-items:center;height:100vh;height:100dvh;color:#555;font-size:1rem;text-align:center;padding:0 1rem}</style>
<body><div id="app"></div>
<script type="module">
const { mount } = await import('./core/surface.js');
const markdown = await (await fetch('./doc')).text();
const history = await (await fetch('./history')).json();
const responses = await (await fetch('./responses')).json();
mount(document.getElementById('app'), { markdown, history, responses, carryEnabled: responses.length > 1, onSubmit: async (r) => {
  const { segments, comments, overallNote, threads, responseIds, mode, redlines } = r;
  const response = await fetch('./submit', { method: 'POST', body: JSON.stringify({ segments, comments, overallNote, threads, responseIds, redlines, mode }) });
  if (response.ok) document.body.innerHTML = '<div class=done>Review sent. You can close this tab.</div>';
}, onCancel: async () => {
  const response = await fetch('./cancel', { method: 'POST' });
  if (response.ok) document.body.innerHTML = '<div class=done>Cancelled. You can close this tab.</div>';
} });
</script>
`, "core/surface.js": '// src/core/render.js\nvar esc = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");\nvar span = (text, base) => text ? `<span data-s="${base}" data-e="${base + text.length}">${esc(text)}</span>` : "";\nfunction inline(text, base) {\n  let out = "", last = 0, m;\n  const re = /`([^`]+)`|\\*\\*(.+?)\\*\\*|\\*(.+?)\\*|\\[([^\\]]+)\\]\\(([^)\\s]+)\\)/g;\n  while (m = re.exec(text)) {\n    out += span(text.slice(last, m.index), base + last);\n    if (m[1] !== void 0) out += `<code>${span(m[1], base + m.index + 1)}</code>`;\n    else if (m[2] !== void 0) out += `<strong>${inline(m[2], base + m.index + 2)}</strong>`;\n    else if (m[3] !== void 0) out += `<em>${inline(m[3], base + m.index + 1)}</em>`;\n    else if (/^(https?:|mailto:|[^:]*$)/.test(m[5])) out += `<a href="${esc(m[5]).replace(/"/g, "&quot;")}" target="_blank" rel="noopener">${inline(m[4], base + m.index + 1)}</a>`;\n    else out += span(m[0], base + m.index);\n    last = m.index + m[0].length;\n  }\n  return out + span(text.slice(last), base + last);\n}\nfunction list(L, i, ind) {\n  const re = /^(\\s*)([-*+]|\\d+[.)])\\s+(.*)$/, tag = /^\\s*\\d/.test(L[i].t) ? "ol" : "ul", items = [];\n  for (let m; i < L.length && (m = re.exec(L[i].t)) && m[1].length >= ind; ) {\n    if (m[1].length > ind) {\n      const [h, j] = list(L, i, m[1].length);\n      items[items.length - 1] += h;\n      i = j;\n      continue;\n    }\n    items.push(inline(m[3], L[i].s + L[i].t.length - m[3].length));\n    i++;\n  }\n  return [`<${tag}>${items.map((x) => `<li>${x}</li>`).join("")}</${tag}>`, i];\n}\nfunction render(md, onBlock, base = 0) {\n  const lines = [];\n  let pos = 0;\n  for (const t of md.split("\\n")) {\n    lines.push({ t, s: pos + base });\n    pos += t.length + 1;\n  }\n  const html = [];\n  let i = 0;\n  const L = (n) => lines[n];\n  const special = (t) => /^(```|-{3,}\\s*$|#{1,6}\\s|\\s*([-*+]|\\d+[.)])\\s|\\s*\\|)/.test(t);\n  while (i < lines.length) {\n    const { t, s } = L(i);\n    let m;\n    if (!t.trim()) {\n      i++;\n      continue;\n    }\n    if (/^-{3,}\\s*$/.test(t)) {\n      html.push("<hr>");\n      i++;\n    } else if (t.startsWith("```")) {\n      const body = [];\n      i++;\n      while (i < lines.length && !L(i).t.startsWith("```")) {\n        body.push(span(L(i).t, L(i).s));\n        i++;\n      }\n      i++;\n      html.push(`<pre><code>${body.join("\\n")}</code></pre>`);\n    } else if (m = /^(#{1,6})\\s+(.*)$/.exec(t)) {\n      html.push(`<h${m[1].length}>${inline(m[2], s + t.length - m[2].length)}</h${m[1].length}>`);\n      i++;\n    } else if (/^\\s*([-*+]|\\d+[.)])\\s/.test(t)) {\n      const [h, j] = list(lines, i, /^\\s*/.exec(t)[0].length);\n      html.push(h);\n      i = j;\n    } else if (/^\\s*\\|/.test(t) && i + 1 < lines.length && /^[\\s|:-]+$/.test(L(i + 1).t) && L(i + 1).t.includes("-")) {\n      const row = (ln, tag) => "<tr>" + [...ln.t.matchAll(/[^|]+/g)].map((c) => {\n        const lead = c[0].length - c[0].trimStart().length;\n        return `<${tag}>${inline(c[0].trim(), ln.s + c.index + lead)}</${tag}>`;\n      }).join("") + "</tr>";\n      const rows = [row(L(i), "th")];\n      i += 2;\n      while (i < lines.length && /^\\s*\\|/.test(L(i).t)) rows.push(row(L(i++), "td"));\n      html.push(`<table>${rows.join("")}</table>`);\n    } else {\n      const ps = [];\n      while (i < lines.length && L(i).t.trim() && (!ps.length || !special(L(i).t))) {\n        ps.push(inline(L(i).t, L(i).s));\n        i++;\n      }\n      html.push(`<p>${ps.join("\\n")}</p>`);\n    }\n    if (onBlock) {\n      const last = lines[Math.min(i, lines.length) - 1];\n      onBlock(s, last.s + last.t.length, html.at(-1));\n    }\n  }\n  return html.join("\\n");\n}\n\n// src/core/anchor.js\nvar anchorOf = ({ anchor, quote, before, after } = {}) => {\n  const value = anchor ?? { quote, before, after };\n  return { quote: value.quote ?? "", before: value.before ?? "", after: value.after ?? "" };\n};\nfunction resolveAnchor(md, r) {\n  const { quote: q, before: b, after: a } = anchorOf(r);\n  const ok = (s, e) => s >= 0 && e <= md.length && s <= e;\n  if (ok(r.start, r.end) && md.slice(r.start, r.end) === q && (r.op !== "insert" || !(b || a) || md.slice(0, r.start).endsWith(b) && md.startsWith(a, r.end))) return { start: r.start, end: r.end };\n  if (r.op === "insert" && !q) {\n    const i = b || a ? md.indexOf(b + a) : -1;\n    return i < 0 ? null : { start: i + b.length, end: i + b.length };\n  }\n  if (!q) return null;\n  const hits = [];\n  for (let i = md.indexOf(q); i >= 0; i = md.indexOf(q, i + 1)) {\n    const s = (b && md.slice(0, i).endsWith(b) ? 1 : 0) + (a && md.startsWith(a, i + q.length) ? 1 : 0);\n    hits.push({ i, s });\n  }\n  if (!hits.length) return null;\n  const hasOffset = Number.isSafeInteger(r.start);\n  const near = (h) => hasOffset ? Math.abs(h.i - r.start) : 0;\n  hits.sort((x, y) => y.s - x.s || near(x) - near(y));\n  if (hits.length > 1 && (!hits[0].s || !hasOffset && hits[0].s === hits[1].s)) return null;\n  return { start: hits[0].i, end: hits[0].i + q.length };\n}\n\n// src/core/track.js\nvar anchorContext = (md, a, b) => ({ quote: md.slice(a, b), before: md.slice(Math.max(0, a - 40), a), after: md.slice(b, b + 40) });\nvar ctx = (md, a, b) => ({ anchor: anchorContext(md, a, b) });\nvar blank = (md, a, b) => !md.slice(a, b).trim();\nfunction pointFor(prev, next, b) {\n  if (prev && prev.b === b) return prev.e;\n  if (next && next.b === b) return next.s;\n  return prev ? prev.e : next ? next.s : 0;\n}\nfunction subtract(a, z, k) {\n  if (k.start === k.end) return k.start > a && k.start < z ? [[a, k.start], [k.start, z]] : [[a, z]];\n  if (k.start >= z || k.end <= a) return [[a, z]];\n  return [[a, k.start], [k.end, z]].filter(([x, y]) => y > x && x >= a && y <= z);\n}\nfunction extract(md, segs, comments = []) {\n  const edits = [];\n  for (let i = 0, j; i < segs.length; i = j) {\n    for (j = i; j < segs.length && segs[j].kind !== "orig"; j++) ;\n    if (j === i) {\n      j++;\n      continue;\n    }\n    const dels = [];\n    let text = "", b;\n    for (const g of segs.slice(i, j)) {\n      if (g.kind === "ins") {\n        text += g.text;\n        b ??= g.b;\n        continue;\n      }\n      const l = dels[dels.length - 1];\n      if (l && g.s >= l.e && blank(md, l.e, g.s)) l.e = g.e;\n      else dels.push({ s: g.s, e: g.e });\n    }\n    dels.forEach((d, k) => edits.push(k === 0 && text ? { op: "replace", start: d.s, end: d.e, text } : { op: "delete", start: d.s, end: d.e }));\n    if (!dels.length && text) {\n      const p = pointFor(segs[i - 1], segs[j], b);\n      edits.push({ op: "insert", start: p, end: p, text });\n    }\n  }\n  const blockers = [...edits], out = [...edits], notes = [];\n  for (const c of comments) {\n    const text = (c.text ?? "").trim();\n    if (!text) continue;\n    const own = edits.find((k) => k.op === "delete" && k.start <= c.start && c.end <= k.end);\n    if (own) {\n      own.text = own.text ? `${own.text}; ${text}` : text;\n      if (c.reopened) own.reopened = true;\n      continue;\n    }\n    let pieces = [[c.start, c.end]];\n    for (const k of blockers) pieces = pieces.flatMap(([a, z]) => subtract(a, z, k));\n    pieces.sort((x, y) => y[1] - y[0] - (x[1] - x[0]));\n    if (!pieces.length || pieces[0][1] <= pieces[0][0]) {\n      notes.push(`Comment on "${md.slice(c.start, c.end).replace(/\\n/g, " ")}": ${text}`);\n      continue;\n    }\n    const [start, end] = pieces[0];\n    const r = { op: "comment", start, end, text };\n    if (c.reopened) r.reopened = true;\n    blockers.push(r);\n    out.push(r);\n  }\n  return { redlines: out.map((r) => ({ ...r, anchor: anchorContext(md, r.start, r.end) })), note: notes.join("\\n") };\n}\nfunction buildReview(md, segs, comments = [], overallNote = "") {\n  const positioned = comments.filter((c) => Number.isSafeInteger(c.start) && Number.isSafeInteger(c.end));\n  const { redlines, note } = extract(md, segs, positioned);\n  for (const c of comments) if (c.reopened && !Number.isSafeInteger(c.start))\n    redlines.push({ op: "comment", anchor: anchorOf(c), reopened: true, text: c.text });\n  const historyNotes = comments.filter((c) => !c.reopened && c.text?.trim() && Number.isSafeInteger(c.start) && Number.isSafeInteger(c.end)).map((c) => ({ ...ctx(md, c.start, c.end), text: c.text.trim() }));\n  return { redlines, note: [overallNote.trim(), note].filter(Boolean).join("\\n"), historyNotes };\n}\n\n// src/core/serialize.js\nfunction reopenedText(h, reply = "") {\n  const q = (s) => `"${s.replace(/\\s+/g, " ")}"`;\n  const earlier = [h.text, ...h.replies ?? []].map(q).join(" \\u2192 ");\n  return `[reopened] earlier: ${earlier}${reply.trim() ? ` \\u2014 new: ${q(reply.trim())}` : ""}`;\n}\n\n// src/core/draft.js\nfunction responseFromText(item, index) {\n  const number = index + 1;\n  return typeof item === "string" ? { id: number, number, text: item } : { id: item.id, number, text: item.text };\n}\nfunction selectDraft(sources, ids, mode = "concat") {\n  const responses = ids ? sources.filter(({ id }) => ids.includes(id)) : sources;\n  if (!responses.length) throw new Error("Draft needs at least one Response");\n  const canvas = mode === "carry" ? [responses.at(-1)] : responses;\n  const marked = canvas.length > 1;\n  let markdown = "";\n  const sections = canvas.map(({ id, text, number }, i) => {\n    const markerStart = markdown.length;\n    if (marked) markdown += `---\n\n###### Response ${number}\n\n`;\n    const start = markdown.length;\n    markdown += text;\n    if (i < canvas.length - 1) markdown += "\\n\\n";\n    return { id, start, end: start + text.length, markerStart, marked };\n  });\n  return { markdown, sections };\n}\n\n// src/core/surface.js\nfunction bubblePos({ rect, w, h, vw, vh, top = 0, gap = 8, prefer = "above" }) {\n  const pad = 8;\n  const ya = rect.top - gap - h, yb = rect.bottom + gap;\n  const fitsA = ya >= top, fitsB = yb + h <= vh - pad;\n  const below = prefer === "below" ? fitsB || !fitsA : !fitsA;\n  const clamp = (v, lo, hi) => Math.max(lo, Math.min(hi, v));\n  return { left: clamp(rect.left + rect.width / 2 - w / 2, pad, vw - w - pad), top: clamp(below ? yb : ya, top, vh - h - pad), below };\n}\nvar BLOCK = "p,li,h1,h2,h3,h4,h5,h6,td,th,pre";\nvar spanBase = (sp) => +(sp.closest("[data-response],[data-marker]")?.dataset.base ?? 0);\nvar spanStart = (sp) => +sp.dataset.s + spanBase(sp);\nvar spanEnd = (sp) => +sp.dataset.e + spanBase(sp);\nfunction selectionOffsets(range, root) {\n  let start = null, end = null;\n  for (const sp of root.querySelectorAll("[data-s]")) {\n    if (!range.intersectsNode(sp)) continue;\n    const s = spanStart(sp), t = sp.firstChild;\n    const a = s + (t === range.startContainer ? range.startOffset : 0);\n    const b = s + (t === range.endContainer ? range.endOffset : +sp.dataset.e - +sp.dataset.s);\n    if (b <= a && !(start === null && t === range.startContainer)) continue;\n    if (start === null) start = a;\n    end = b;\n  }\n  return start === null || end <= start ? null : [start, end];\n}\nfunction domSegments(root) {\n  const ids = /* @__PURE__ */ new Map(), segs = [], w = document.createTreeWalker(root, NodeFilter.SHOW_TEXT);\n  for (let t; t = w.nextNode(); ) {\n    if (!t.data) continue;\n    const el = t.parentElement, blk = el.closest(BLOCK);\n    if (!ids.has(blk)) ids.set(blk, ids.size);\n    const b = ids.get(blk);\n    if (el.closest("ins")) segs.push({ kind: "ins", text: t.data, b });\n    else if (el.dataset.s !== void 0) segs.push({ kind: el.closest("del") ? "del" : "orig", s: spanStart(el), e: spanEnd(el), text: t.data, b });\n  }\n  return segs;\n}\nfunction offsetsToRanges(root, a, b) {\n  const out = [];\n  for (const sp of root.querySelectorAll("[data-s]")) {\n    const s = spanStart(sp), e = spanEnd(sp);\n    if (e <= a || s >= b) continue;\n    const r = new Range();\n    r.setStart(sp.firstChild, Math.max(a, s) - s);\n    r.setEnd(sp.firstChild, Math.min(b, e) - s);\n    out.push(r);\n  }\n  return out;\n}\nvar setCaret = ({ n, o }) => {\n  const r = document.createRange();\n  r.setStart(n, o);\n  r.collapse(true);\n  const s = getSelection();\n  s.removeAllRanges();\n  s.addRange(r);\n};\nvar idx = (n) => [...n.parentNode.childNodes].indexOf(n);\nvar blockOf = (n) => (n.nodeType === 3 ? n.parentElement : n).closest?.(BLOCK) ?? null;\nfunction splitSpan(sp, off) {\n  const s = +sp.dataset.s, t = sp.firstChild.data, r = sp.cloneNode(false);\n  r.textContent = t.slice(off);\n  r.dataset.s = s + off;\n  sp.dataset.e = s + off;\n  sp.firstChild.data = t.slice(0, off);\n  const d = sp.parentElement;\n  if (d.tagName === "DEL") {\n    const d2 = d.cloneNode(false);\n    d2.append(r);\n    d.after(d2);\n  } else sp.after(r);\n  return r;\n}\nfunction trackDelete(units, atEnd) {\n  const targets = units.map(([t, a, b]) => {\n    if (t.parentElement.closest("ins")) {\n      if (b < t.length) t.splitText(b);\n      return a > 0 ? t.splitText(a) : t;\n    }\n    const sp = t.parentElement;\n    if (b < t.length) splitSpan(sp, b);\n    return a > 0 ? splitSpan(sp, a) : sp;\n  });\n  const m1 = document.createComment(""), m2 = document.createComment(""), insEls = /* @__PURE__ */ new Set();\n  targets[0].before(m1);\n  targets[targets.length - 1].after(m2);\n  for (const x of targets) {\n    if (x.nodeType === 3) {\n      insEls.add(x.parentElement.closest("ins"));\n      x.remove();\n    } else {\n      const d = document.createElement("del");\n      x.replaceWith(d);\n      d.append(x);\n    }\n  }\n  for (const i of insEls) if (!i.textContent) i.replaceWith(...i.childNodes);\n  const [keep, drop] = atEnd ? [m2, m1] : [m1, m2];\n  drop.remove();\n  const p = keep.parentNode;\n  let pt = { n: p, o: idx(keep) };\n  if (p.tagName === "INS") {\n    if (keep.previousSibling?.nodeType === 3) pt = { n: keep.previousSibling, o: keep.previousSibling.length };\n    else if (keep.nextSibling?.nodeType === 3) pt = { n: keep.nextSibling, o: 0 };\n  }\n  keep.remove();\n  return pt;\n}\nfunction boundary({ n, o }) {\n  if (n.nodeType === 3) {\n    const ins = n.parentElement.closest("ins"), sp = n.parentElement.closest("[data-s]");\n    if (sp && !ins && o > 0 && o < n.length) splitSpan(sp, o);\n    const top = ins ?? (sp ? sp.closest("del") || sp : n);\n    return [top.parentNode, o === 0 ? idx(top) : idx(top) + 1];\n  }\n  const wrap = n.closest?.("del,ins.nl");\n  return wrap ? [wrap.parentNode, o === 0 ? idx(wrap) : idx(wrap) + 1] : [n, o];\n}\nfunction insertText(pt, text) {\n  const { n, o } = pt, own = n.nodeType === 3 && n.parentElement.closest("ins:not(.nl)");\n  if (own) {\n    n.insertData(o, text);\n    return { n, o: o + text.length };\n  }\n  const [parent, i] = boundary(pt), prev = parent.childNodes[i - 1], next = parent.childNodes[i];\n  const plain = (x) => x?.tagName === "INS" && !x.classList.contains("nl");\n  if (plain(prev)) {\n    const t = prev.lastChild;\n    t.appendData(text);\n    return { n: t, o: t.length };\n  }\n  if (plain(next)) {\n    const t = next.firstChild;\n    t.insertData(0, text);\n    return { n: t, o: text.length };\n  }\n  const e = document.createElement("ins");\n  e.textContent = text;\n  parent.insertBefore(e, next ?? null);\n  return { n: e.firstChild, o: text.length };\n}\nfunction insertAny(pt, text) {\n  for (const part of text.split(/(\\n)/)) {\n    if (part === "\\n") {\n      const [parent, i] = boundary(pt), e = document.createElement("ins");\n      e.className = "nl";\n      e.textContent = "\\n";\n      parent.insertBefore(e, parent.childNodes[i] ?? null);\n      pt = { n: parent, o: idx(e) + 1 };\n    } else if (part) pt = insertText(pt, part);\n  }\n  return pt;\n}\nfunction renderDraft(doc, draft, sourceNodes) {\n  const fragment = document.createDocumentFragment();\n  for (const section of draft.sections) {\n    const id = String(section.id);\n    if (section.marked) {\n      const marker = document.createElement("div");\n      marker.dataset.marker = "";\n      marker.dataset.base = section.markerStart;\n      marker.style.display = "contents";\n      marker.innerHTML = render(draft.markdown.slice(section.markerStart, section.start));\n      fragment.append(marker);\n    }\n    let node = sourceNodes.get(id);\n    if (!node) {\n      node = document.createElement("div");\n      node.innerHTML = render(draft.markdown.slice(section.start, section.end));\n      sourceNodes.set(id, node);\n    }\n    node.dataset.response = id;\n    node.dataset.base = section.start;\n    node.style.display = "contents";\n    fragment.append(node);\n  }\n  doc.replaceChildren(fragment);\n  for (const [id, node] of sourceNodes) if (node.parentNode !== doc) sourceNodes.delete(id);\n}\nfunction remapComment(comment, oldSections, newSections) {\n  if (comment.start == null || comment.end == null) return { status: "active", comment };\n  const sectionAt = (sections, offset) => sections.find((section) => offset >= section.start && offset <= section.end);\n  const byId = new Map(newSections.map((section) => [section.id, section]));\n  const oldStart = sectionAt(oldSections, comment.start), oldEnd = sectionAt(oldSections, comment.end);\n  const start = byId.get(oldStart?.id), end = byId.get(oldEnd?.id);\n  if (!oldStart || !oldEnd) return { status: "active", comment };\n  if (!start || !end) return { status: "hidden", saved: {\n    comment,\n    startId: oldStart.id,\n    endId: oldEnd.id,\n    startOffset: comment.start - oldStart.start,\n    endOffset: comment.end - oldEnd.start\n  } };\n  return { status: "active", comment: { ...comment, start: comment.start + start.start - oldStart.start, end: comment.end + end.start - oldEnd.start } };\n}\nfunction anchorHistory(history, markdown) {\n  return history.map((item) => ({ ...item, pos: resolveAnchor(markdown, { op: "comment", anchor: anchorOf(item) }) }));\n}\nfunction mountTooltips(root, tip, signal) {\n  let target = null, timer;\n  const hide = () => {\n    clearTimeout(timer);\n    tip.classList.remove("on");\n    target?.removeAttribute("aria-describedby");\n    target = null;\n  };\n  const show = (node, delay) => {\n    const el = node.closest?.("[data-tip]");\n    if (!el || el === target) return;\n    hide();\n    timer = setTimeout(() => {\n      if (!el.isConnected) return;\n      const [text, key] = el.dataset.tip.split(" \\u2014 ");\n      tip.replaceChildren(text);\n      if (key) {\n        const k = document.createElement("kbd");\n        k.textContent = key;\n        tip.append(k);\n      }\n      const p = bubblePos({\n        rect: el.getBoundingClientRect(),\n        w: tip.offsetWidth,\n        h: tip.offsetHeight,\n        vw: innerWidth,\n        vh: innerHeight,\n        gap: 6,\n        prefer: el.closest(".bubble") ? "above" : "below"\n      });\n      tip.style.left = p.left + "px";\n      tip.style.top = p.top + "px";\n      tip.style.setProperty("--dy", p.below ? "-3px" : "3px");\n      el.setAttribute("aria-describedby", tip.id);\n      target = el;\n      tip.classList.add("on");\n    }, delay);\n  };\n  const onOver = (e) => show(e.target, 450), onOut = (e) => {\n    if (!e.relatedTarget || !target?.contains(e.relatedTarget)) hide();\n  };\n  const onFocus = (e) => {\n    if (e.target.matches?.(":focus-visible")) show(e.target, 150);\n  };\n  root.addEventListener("mouseover", onOver, { signal });\n  root.addEventListener("mouseout", onOut, { signal });\n  root.addEventListener("focusin", onFocus, { signal });\n  root.addEventListener("focusout", hide, { signal });\n  root.addEventListener("mousedown", hide, { signal });\n  return hide;\n}\nfunction mountSelectionBubble(root, doc, bub, bar, { mod, selRange, unitsIn, strike, addComment, toast, tipHide }, signal) {\n  const listen = (target, type, fn, options = {}) => target.addEventListener(\n    type,\n    fn,\n    { ...typeof options === "boolean" ? { capture: options } : options, signal }\n  );\n  let down = false, raf = 0;\n  const hide = () => bub.classList.remove("on");\n  const update = () => {\n    const range = selRange(), rect = range && !range.collapsed && root.dataset.view === "all" && !down ? range.getBoundingClientRect() : null;\n    if (!rect || !rect.width && !rect.height || rect.bottom < 0 || rect.top > innerHeight) return hide();\n    const dead = !unitsIn(range).length, strikeButton = bub.querySelector(".bst");\n    strikeButton.setAttribute("aria-disabled", dead);\n    strikeButton.dataset.tip = dead ? "Already struck through" : `Strike through \\u2014 ${mod}\\u21E7X`;\n    const p = bubblePos({ rect, w: bub.offsetWidth, h: bub.offsetHeight, vw: innerWidth, vh: innerHeight, top: bar.getBoundingClientRect().bottom + 6 });\n    bub.style.left = p.left + "px";\n    bub.style.top = p.top + "px";\n    bub.dataset.side = p.below ? "below" : "above";\n    bub.classList.add("on");\n  };\n  const soon = () => {\n    clearTimeout(raf);\n    raf = setTimeout(update, 16);\n  };\n  const onDocDown = () => {\n    down = true;\n  };\n  const onMouseDown = (e) => {\n    if (!bub.contains(e.target)) hide();\n  };\n  const onMouseUp = () => {\n    if (down) {\n      down = false;\n      soon();\n    }\n  };\n  const onKey = (e) => {\n    if (e.key === "Escape") {\n      hide();\n      tipHide();\n    } else if (!(e.metaKey || e.ctrlKey || e.altKey) && (e.key.length === 1 || /^(Enter|Backspace|Delete)$/.test(e.key))) hide();\n  };\n  listen(document, "selectionchange", soon);\n  listen(window, "scroll", soon, { capture: true, passive: true });\n  listen(window, "resize", soon);\n  listen(doc, "mousedown", onDocDown);\n  listen(document, "mousedown", onMouseDown, true);\n  listen(document, "mouseup", onMouseUp);\n  listen(root, "keydown", onKey);\n  bub.onmousedown = (e) => e.preventDefault();\n  for (const [selector, action] of [[".bst", strike], [".bcm", addComment], [".brp", () => {\n    doc.focus({ preventScroll: true });\n    toast("Type to replace the selection");\n  }]]) {\n    bub.querySelector(selector).onclick = () => {\n      tipHide();\n      action();\n      hide();\n    };\n  }\n  return { hide, dispose() {\n    clearTimeout(raf);\n  } };\n}\nfunction wireReviewControls(root, doc, { send, cancel, share, togglePane, addComment, strike, setView, undo, redo }, signal) {\n  root.querySelector(".send").onclick = send;\n  root.querySelector(".cancel").onclick = cancel;\n  if (share) root.querySelector(".share").onclick = share;\n  root.querySelector(".tg").onclick = togglePane;\n  for (const [selector, action] of [[".cm", addComment], [".st", strike]]) {\n    const button = root.querySelector(selector);\n    button.onmousedown = (e) => e.preventDefault();\n    button.onclick = action;\n  }\n  for (const button of root.querySelectorAll(".seg button")) button.onclick = () => setView(button.dataset.v, button);\n  const onKey = (e) => {\n    const mod = e.metaKey || e.ctrlKey;\n    if (mod && e.key === "Enter") {\n      e.preventDefault();\n      send();\n    } else if (mod && e.altKey && e.code === "KeyM") {\n      e.preventDefault();\n      addComment();\n    } else if (mod && e.shiftKey && !e.altKey && e.code === "KeyX" && e.target.tagName !== "TEXTAREA") {\n      e.preventDefault();\n      strike();\n    } else if (mod && e.target === doc && !e.altKey && ["z", "y"].includes(e.key.toLowerCase())) {\n      e.preventDefault();\n      e.key.toLowerCase() === "y" || e.shiftKey ? redo() : undo();\n    }\n  };\n  root.addEventListener("keydown", onKey, { signal });\n}\nfunction mountTrackedEditor(doc, { view, checkpoint, resetKind, undo, redo, getLastRange, refresh, toast }, signal) {\n  const live = () => {\n    const out = [], walker = document.createTreeWalker(doc, NodeFilter.SHOW_TEXT);\n    for (let text; text = walker.nextNode(); ) {\n      const parent = text.parentElement;\n      if (text.data && (parent.closest("ins") || parent.dataset.s !== void 0 && !parent.closest("del"))) out.push(text);\n    }\n    return out;\n  };\n  function liveUnit(point, direction) {\n    const range = document.createRange();\n    range.setStart(point.n, point.o);\n    range.collapse(true);\n    const block = blockOf(point.n);\n    let best = null;\n    const keep = (unit) => unit && (!block || blockOf(unit[0]) === block ? unit : null);\n    for (const text of live()) {\n      if (text === point.n) {\n        if (direction > 0) {\n          if (point.o < text.length) return keep([text, point.o, point.o + 1]);\n          continue;\n        }\n        if (point.o > 0) best = [text, point.o - 1, point.o];\n        break;\n      }\n      if (range.comparePoint(text, text.length) < 0) {\n        if (direction < 0) best = [text, text.length - 1, text.length];\n        continue;\n      }\n      if (direction > 0 && range.comparePoint(text, 0) > 0) best = [text, 0, 1];\n      break;\n    }\n    return keep(best);\n  }\n  function extend(point, direction, word) {\n    let current = point, seen = false;\n    for (let n = 0; n < 500; n++) {\n      const unit = liveUnit(current, direction);\n      if (!unit) break;\n      const whitespace = /\\s/.test(unit[0].data[unit[1]]);\n      if (word && seen && whitespace) break;\n      if (word && !whitespace) seen = true;\n      current = direction < 0 ? { n: unit[0], o: unit[1] } : { n: unit[0], o: unit[2] };\n      if (!word) break;\n    }\n    if (current === point) return null;\n    const range = document.createRange(), [start, end] = direction < 0 ? [current, point] : [point, current];\n    range.setStart(start.n, start.o);\n    range.setEnd(end.n, end.o);\n    return range;\n  }\n  function unitsIn(range) {\n    const out = [];\n    for (const text of live()) {\n      if (!range.intersectsNode(text)) continue;\n      const start = text === range.startContainer ? range.startOffset : 0, end = text === range.endContainer ? range.endOffset : text.length;\n      if (end > start) out.push([text, start, end]);\n    }\n    return out;\n  }\n  let lastEnd = null;\n  function apply(range, text, backward) {\n    let point;\n    if (!range.collapsed) {\n      const units = unitsIn(range);\n      point = units.length ? trackDelete(units, !backward) : { n: range.endContainer, o: range.endOffset };\n    } else point = { n: range.startContainer, o: range.startOffset };\n    if (text) point = insertAny(point, text);\n    setCaret(point);\n    lastEnd = point;\n    refresh();\n  }\n  const selRange = () => {\n    const selection = getSelection(), range = selection.rangeCount && selection.getRangeAt(0);\n    return range && doc.contains(range.commonAncestorContainer) ? range : null;\n  };\n  const toRange = (source) => {\n    const range = document.createRange();\n    range.setStart(source.startContainer, source.startOffset);\n    range.setEnd(source.endContainer, source.endOffset);\n    return range;\n  };\n  const liveText = (range) => {\n    const fragment = range.cloneContents();\n    fragment.querySelectorAll("del").forEach((del) => del.remove());\n    return fragment.textContent;\n  };\n  const beforeInput = (event) => {\n    const type = event.inputType;\n    if (type === "insertCompositionText") return;\n    event.preventDefault();\n    if (view() !== "all") return;\n    if (type === "historyUndo") return undo();\n    if (type === "historyRedo") return redo();\n    let range = selRange(), text = "", backward = false;\n    if (!range) return;\n    if (/^insert(Text|Paragraph|LineBreak|FromPaste|FromYank|FromPasteAsQuotation|ReplacementText)$/.test(type)) {\n      text = /Paragraph|LineBreak/.test(type) ? "\\n" : event.data ?? event.dataTransfer?.getData("text/plain") ?? "";\n      text = text.replace(/\\r\\n?/g, "\\n");\n      if (type === "insertReplacementText" && event.getTargetRanges?.()[0]) range = toRange(event.getTargetRanges()[0]);\n      if (!text) return;\n    } else if (type.startsWith("delete")) {\n      backward = /Backward/.test(type);\n      if (range.collapsed) {\n        const targetRange = event.getTargetRanges?.()[0];\n        range = /^delete(Content|Word)(Backward|Forward)$/.test(type) ? extend({ n: range.startContainer, o: range.startOffset }, backward ? -1 : 1, /Word/.test(type)) : targetRange && toRange(targetRange);\n        if (!range) return;\n      }\n    } else return;\n    if (!(lastEnd && range.collapsed && range.startContainer === lastEnd.n && range.startOffset === lastEnd.o)) resetKind();\n    checkpoint(type === "insertText" ? "type" : type === "deleteContentBackward" ? "back" : type === "deleteContentForward" ? "fwd" : "op");\n    apply(range, text, backward);\n  };\n  const copy = (event) => {\n    const range = selRange();\n    if (range && !range.collapsed) {\n      event.clipboardData.setData("text/plain", liveText(range));\n      event.preventDefault();\n    }\n  };\n  const cut = (event) => {\n    const range = selRange();\n    if (!range || range.collapsed || view() !== "all") return event.preventDefault();\n    event.clipboardData.setData("text/plain", liveText(range));\n    event.preventDefault();\n    checkpoint("op");\n    apply(range, "", false);\n  };\n  const prevent = (event) => event.preventDefault();\n  doc.addEventListener("beforeinput", beforeInput, { signal });\n  doc.addEventListener("copy", copy, { signal });\n  doc.addEventListener("cut", cut, { signal });\n  doc.addEventListener("drop", prevent, { signal });\n  doc.addEventListener("dragstart", prevent, { signal });\n  function strike() {\n    const range = selRange() ?? getLastRange();\n    if (view() !== "all" || !range || range.collapsed) return toast("Select some text to strike");\n    if (!unitsIn(range).length) return toast("Nothing left to strike there");\n    checkpoint("op");\n    resetKind();\n    apply(range, "", false);\n  }\n  return { selRange, unitsIn, liveText, strike };\n}\nfunction mountChangeList(root, doc, chgs, margin, { comments, history, markdown, rngs, removeComment, reject, setHot, threadIsOpen, reopen, noting, drafts, mod, alt }) {\n  let resolvedOpen = false;\n  function renderResolved() {\n    const resolved = history().filter((item) => !threadIsOpen(item));\n    if (!resolved.length) return;\n    const li = document.createElement("li"), details = document.createElement("details"), summary = document.createElement("summary");\n    li.className = "rs";\n    details.open = resolvedOpen;\n    details.ontoggle = () => {\n      resolvedOpen = details.open;\n    };\n    summary.textContent = `Resolved (${resolved.length})`;\n    details.append(summary);\n    for (const item of resolved) {\n      const row = document.createElement("div");\n      row.className = "rh";\n      row.innerHTML = \'<span class="k"><span></span><span></span></span><span class="q"></span><span class="t"></span><div class="act"><button type="button" class="rr" data-tip="Reopen this comment as-is">Restore</button><button type="button" class="rn" data-tip="Reopen with a new note">Add note</button></div>\';\n      const [round, replies] = row.querySelectorAll(".k span");\n      round.textContent = "Round " + item.round;\n      replies.textContent = (item.replies.length ? item.replies.length + " repl" + (item.replies.length > 1 ? "ies" : "y") + " \\xB7 " : "") + (item.pos ? "" : "unanchored");\n      row.querySelector(".q").textContent = "\\u201C" + anchorOf(item).quote.replace(/\\s+/g, " ") + "\\u201D";\n      row.querySelector(".t").textContent = item.text;\n      row.onmouseenter = () => setHot(item.pos ? { start: item.pos.start, end: item.pos.end } : null);\n      row.onmouseleave = () => setHot(null);\n      row.onclick = () => item.pos && offsetsToRanges(doc, item.pos.start, item.pos.end)[0]?.startContainer.parentElement.scrollIntoView({ block: "center", behavior: "smooth" });\n      row.querySelector(".rr").onclick = (event) => {\n        event.stopPropagation();\n        reopen(item);\n      };\n      row.querySelector(".rn").onclick = (event) => {\n        event.stopPropagation();\n        noting.has(item.id) ? noting.delete(item.id) : noting.add(item.id);\n        render2();\n      };\n      if (noting.has(item.id)) {\n        const textarea = document.createElement("textarea"), go = document.createElement("button");\n        textarea.placeholder = "New note on this thread\\u2026";\n        textarea.setAttribute("aria-label", "Add note to resolved comment");\n        textarea.value = drafts.get(item.id) ?? "";\n        textarea.oninput = () => drafts.set(item.id, textarea.value);\n        textarea.onclick = (event) => event.stopPropagation();\n        textarea.onkeydown = (event) => {\n          if ((event.metaKey || event.ctrlKey) && event.key === "Enter" && textarea.value.trim()) {\n            event.preventDefault();\n            event.stopPropagation();\n            reopen(item, textarea.value.trim());\n          }\n        };\n        go.type = "button";\n        go.textContent = "Reopen with note";\n        go.className = "go";\n        go.dataset.tip = `Reopen with your note \\u2014 ${mod}\\u21B5`;\n        go.onclick = (event) => {\n          event.stopPropagation();\n          if (textarea.value.trim()) reopen(item, textarea.value.trim());\n          else textarea.focus();\n        };\n        row.append(textarea, go);\n        setTimeout(() => textarea.focus(), 0);\n      }\n      details.append(row);\n    }\n    li.append(details);\n    chgs.append(li);\n  }\n  function render2() {\n    const groups = [];\n    for (const element of doc.querySelectorAll("ins,del")) {\n      const group = groups.at(-1);\n      let join = group && group.tag === element.tagName;\n      if (join) {\n        const range = document.createRange();\n        range.setStartAfter(group.els.at(-1));\n        range.setEndBefore(element);\n        join = !range.cloneContents().querySelector("[data-s]");\n      }\n      if (join) group.els.push(element);\n      else groups.push({ tag: element.tagName, els: [element] });\n    }\n    const items = groups.map((group) => ({ node: group.els[0], group }));\n    for (const comment of comments()) items.push({ node: rngs(comment)[0]?.startContainer, comment });\n    items.sort((a, b) => !a.node || !b.node ? 0 : a.node.compareDocumentPosition(b.node) & Node.DOCUMENT_POSITION_FOLLOWING ? -1 : 1);\n    const count = root.querySelector(".count");\n    count.textContent = `${items.length} change${items.length === 1 ? "" : "s"}`;\n    root.querySelector(".n").textContent = items.length || "";\n    chgs.replaceChildren();\n    if (!items.length) {\n      const li = document.createElement("li");\n      li.className = "empty";\n      li.textContent = `Nothing changed yet. Click into the page and type or delete: it is tracked. Select text and press ${mod}${alt}M to comment, ${mod}\\u21E7X to strike.`;\n      chgs.append(li);\n    }\n    for (const { group, comment } of items) {\n      const li = document.createElement("li"), kind = comment ? "c" : group.tag === "INS" ? "i" : "d";\n      const label = comment?.hist ? "Reopened" : { c: "Comment", i: "Inserted", d: "Deleted" }[kind];\n      const text = comment ? comment.text || (comment.hist ? comment.hist.text : "(empty)") : group.els.map((element) => element.textContent).join("").replace(/\\n/g, "\\u21B5 ");\n      li.className = "chg " + kind;\n      li.innerHTML = \'<span class="k"></span><button type="button"></button><span class="t"></span>\' + (comment ? \'<span class="q"></span>\' : "");\n      li.querySelector(".k").textContent = label;\n      li.querySelector("button").textContent = comment ? comment.hist ? "Resolve" : "Delete" : "Reject";\n      li.querySelector("button").dataset.tip = comment ? comment.hist ? "Resolve this note (not sent)" : "Delete this comment" : "Reject this change, restore the original";\n      li.querySelector(".t").textContent = text;\n      if (comment) li.querySelector(".q").textContent = "\\u201C" + (comment.hist ? anchorOf(comment.hist).quote : markdown().slice(comment.start, comment.end)).replace(/\\s+/g, " ") + "\\u201D";\n      li.querySelector("button").onclick = (event) => {\n        event.stopPropagation();\n        comment ? removeComment(comment.id, true) : reject(group);\n      };\n      li.onmouseenter = () => setHot(comment ?? null, group ? group.els : []);\n      li.onmouseleave = () => setHot(null);\n      li.onclick = () => {\n        if (comment) margin.querySelector(`[data-id="${comment.id}"] textarea`)?.focus();\n        (group?.els[0] ?? rngs(comment)[0]?.startContainer.parentElement)?.scrollIntoView({ block: "center", behavior: "smooth" });\n      };\n      chgs.append(li);\n    }\n    renderResolved();\n  }\n  return { render: render2 };\n}\nfunction mountCommentLayout(doc, margin, svg, stage, { comments, view, rngs, findComment, makeBalloon }) {\n  function syncBalloons() {\n    const have = new Map([...margin.querySelectorAll(".balloon")].map((balloon) => [+balloon.dataset.id, balloon]));\n    for (const [id, balloon] of have) if (!findComment(id)) balloon.remove();\n    for (const comment of comments()) if (!have.has(comment.id)) {\n      const balloon = makeBalloon(comment);\n      margin.append(balloon);\n      balloon.grow();\n    }\n    for (const balloon of margin.querySelectorAll(".balloon")) balloon.grow();\n  }\n  function layout() {\n    svg.replaceChildren();\n    if (view() !== "all" || !matchMedia("(min-width:900px)").matches) {\n      margin.style.height = "";\n      for (const balloon of margin.children) balloon.style.top = "";\n      return;\n    }\n    const base = stage.getBoundingClientRect(), marginRect = margin.getBoundingClientRect(), paper = doc.getBoundingClientRect();\n    let y = 0, paths = "";\n    const items = comments().map((comment) => ({ comment, rect: rngs(comment)[0]?.getClientRects()[0] })).filter((item) => item.rect).sort((a, b) => a.rect.top - b.rect.top);\n    for (const { comment, rect } of items) {\n      const balloon = margin.querySelector(`[data-id="${comment.id}"]`);\n      if (!balloon) continue;\n      const top = Math.max(rect.top - marginRect.top - 4, y);\n      balloon.style.top = top + "px";\n      y = top + balloon.offsetHeight + 10;\n      const x1 = rect.right - base.left, y1 = rect.top + rect.height / 2 - base.top, xm = paper.right - base.left, x2 = marginRect.left - base.left, y2 = top + (marginRect.top - base.top) + 16;\n      paths += `<path d="M${x1} ${y1}H${xm + 4}L${x2} ${y2}"/>`;\n    }\n    for (const comment of comments()) {\n      if (items.some((item) => item.comment === comment)) continue;\n      const balloon = margin.querySelector(`[data-id="${comment.id}"]`);\n      if (!balloon) continue;\n      balloon.style.top = y + "px";\n      y += balloon.offsetHeight + 10;\n    }\n    margin.style.height = y + "px";\n    svg.innerHTML = paths;\n  }\n  return { syncBalloons, layout };\n}\nfunction surfaceReview(markdown, doc, comments, overallNote, responseIds) {\n  const segments = domSegments(doc);\n  const submittedComments = comments.filter((comment) => comment.hist || comment.start != null && comment.text.trim()).map((comment) => comment.hist ? {\n    ...comment.start == null ? {} : { start: comment.start, end: comment.end },\n    threadId: comment.hist.id,\n    anchor: anchorOf(comment.hist),\n    reopened: true,\n    text: reopenedText(comment.hist, comment.text)\n  } : { start: comment.start, end: comment.end, text: comment.text.trim() });\n  const { redlines, note } = buildReview(markdown, segments, submittedComments, overallNote);\n  return {\n    redlines,\n    note,\n    segments,\n    comments: submittedComments,\n    overallNote,\n    threads: comments.filter((comment) => comment.hist).map((comment) => ({ id: comment.hist.id, reply: comment.text.trim() })),\n    responseIds\n  };\n}\nfunction renderSources(root, sources, chosen) {\n  const list2 = root.querySelector(".source-list");\n  list2.replaceChildren();\n  for (let i = sources.length - 1; i >= 0; i--) {\n    const response = sources[i];\n    const label = document.createElement("label"), input = document.createElement("input");\n    input.type = "checkbox";\n    input.checked = chosen.has(response.id);\n    input.dataset.responseIndex = i;\n    label.append(input, document.createTextNode(`Response ${response.number}: ${response.text.slice(0, 100).replace(/\\s+/g, " ")}`));\n    list2.append(label);\n  }\n  root.querySelector(".sources").hidden = sources.length < 2;\n}\nfunction caretOffset(range, root) {\n  if (!range) return null;\n  if (!range?.collapsed) return selectionOffsets(range, root)?.[0] ?? null;\n  const node = range.startContainer.nodeType === 3 ? range.startContainer.parentElement.closest("[data-s]") : range.startContainer.childNodes[range.startOffset]?.closest?.("[data-s]");\n  if (!node || !root.contains(node)) return null;\n  return spanStart(node) + (range.startContainer.nodeType === 3 ? range.startOffset : 0);\n}\nvar CSS_TEXT = `\n.rl{--bar:3.4rem;--desk:oklch(.905 .014 82);--paper:oklch(.996 .004 90);--ink:oklch(.25 .02 265);--mute:oklch(.5 .02 265);\n --line:oklch(.86 .012 82);--chrome:oklch(.985 .007 88);--ui:oklch(.42 .13 258);--ins:oklch(.5 .19 258);--del:oklch(.53 .21 25);\n --cmt:oklch(.97 .035 92);--cmt-line:oklch(.72 .13 82);\n font:15px/1.4 "Avenir Next","Segoe UI","Helvetica Neue",Arial,sans-serif;color:var(--ink);background:var(--desk);min-height:100vh;box-sizing:border-box}\n.rl *{box-sizing:border-box}\n.rl button{font:inherit;color:inherit;cursor:pointer}\n.rl .bar{position:sticky;top:0;z-index:30;height:var(--bar);display:flex;align-items:center;gap:.9rem;padding:0 1rem;background:var(--chrome);border-bottom:1px solid var(--line)}\n.rl .sources{position:relative;font-size:.8rem}.rl .sources summary{cursor:pointer;list-style:none;display:inline-flex;align-items:center;min-height:2rem;padding:0 .6rem;border:1px solid var(--line);border-radius:6px;background:#fff;white-space:nowrap;transition:border-color .15s,background-color .15s}.rl .sources summary:hover,.rl .sources[open] summary{border-color:var(--mute)}.rl .sources summary::-webkit-details-marker{display:none}.rl .source-list{position:absolute;top:calc(100% + .3rem);left:0;z-index:32;min-width:15rem;max-height:60vh;overflow:auto;background:var(--chrome);border:1px solid var(--line);border-radius:6px;box-shadow:0 8px 20px #0002;padding:.35rem}.rl .source-list label{display:flex;align-items:center;gap:.45rem;padding:.35rem;border-radius:4px;cursor:pointer}.rl .source-list label:hover{background:oklch(.95 .03 90)}\n.rl .carry-mode{display:flex;gap:.25rem}.rl .carry-mode button{min-height:2rem;white-space:nowrap;transition:border-color .15s,background-color .15s}.rl .carry-mode button:hover{border-color:var(--mute)}.rl .carry-mode button[aria-pressed=true]:hover{background:oklch(.36 .13 258);border-color:oklch(.36 .13 258)}.rl .carry-mode[hidden],.rl .carry-sources[hidden],.rl .carry-list[hidden]{display:none}.rl .carry-mode button{border:1px solid var(--line);border-radius:6px;background:var(--chrome);padding:0 .65rem}.rl .carry-mode button[aria-pressed=true]{background:var(--ui);color:white}.rl .main{display:flex}.rl .carry-sources{display:flex;flex:0 0 min(22rem,40vw);flex-direction:column;gap:.75rem;max-height:calc(100vh - var(--bar));overflow:auto;padding:.75rem;background:var(--chrome);border-right:1px solid var(--line)}.rl .carry-source{flex:1;min-width:0;overflow:auto;padding:.75rem;border:1px solid var(--line);background:var(--paper);user-select:text}.rl .carry-source h3{margin:0 0 .5rem;font-size:.85rem}.rl .carry-list{display:flex;gap:.5rem;flex-wrap:wrap;padding:.5rem}.rl .carry-item{display:flex;align-items:center;gap:.5rem;max-width:100%;border:1px solid var(--line);border-radius:6px;padding:.3rem .4rem;background:var(--cmt);font-size:.84rem}.rl .carry-item>span{min-width:0;overflow-wrap:anywhere}.rl .carry-item input{width:14rem;max-width:100%;min-height:1.9rem;margin:0;font:inherit;padding:0 .5rem;border:1px solid var(--line);border-radius:4px;background:#fff;color:var(--ink)}.rl .carry-item .btn{min-height:1.9rem;padding:0 .6rem;font-size:.8rem}.rl .doc ::highlight(rl-carry){background:oklch(.88 .12 145/.8)}\n.rl .carry-marker{position:absolute;z-index:4;width:2px;background:var(--ui);pointer-events:none}.rl .carry-marker::before{content:attr(data-response);position:absolute;bottom:100%;left:-.35rem;padding:.08rem .25rem;background:var(--ui);color:#fff;border-radius:3px;font-weight:600;font-size:.68rem;line-height:1.2;white-space:nowrap}\n.rl .brand{font-weight:700;letter-spacing:-.01em;font-size:1.05rem;display:flex;align-items:center;gap:.45rem;margin-right:.4rem}\n.rl .brand i{width:.55rem;height:1.1rem;border-radius:1px;background:var(--del);transform:skewX(-14deg)}\n.rl .seg{display:inline-flex;flex:none;border:1px solid var(--line);border-radius:6px;overflow:hidden;background:#fff}\n.rl .seg button{border:0;background:none;min-height:calc(2rem - 2px);padding:0 .75rem;font-size:.86rem;color:var(--mute);white-space:nowrap;transition:background-color .15s,color .15s}\n.rl .seg button:hover{color:var(--ink);background:oklch(0 0 0/.05)}\n.rl .seg button[aria-pressed=true]{background:var(--ui);color:#fff}.rl .seg button[aria-pressed=true]:hover{background:oklch(.36 .13 258);color:#fff}.rl .seg button:focus-visible{outline-offset:-2px}\n.rl .sp{flex:1}\n.rl .count{font-size:.84rem;color:var(--mute);font-variant-numeric:tabular-nums;white-space:nowrap}\n.rl .btn{display:inline-flex;align-items:center;justify-content:center;min-height:2rem;border:1px solid var(--line);background:#fff;border-radius:6px;padding:0 .8rem;font-size:.86rem;white-space:nowrap;transition:border-color .15s,background-color .15s,color .15s}\n.rl .btn:hover{border-color:var(--mute)}.rl .btn:active{background:oklch(.95 .01 88)}\n.rl .btn[hidden]{display:none}\n.rl .btn.ghost{background:none;border-color:transparent;color:var(--mute)}\n.rl .btn.ghost:hover{color:var(--ink);background:oklch(0 0 0/.05)}.rl .btn.ghost:active{background:oklch(0 0 0/.09)}\n.rl .btn.go{background:var(--ui);border-color:var(--ui);color:#fff;font-weight:650;padding:0 1.05rem;font-size:.86rem}\n.rl .btn.go:hover{background:oklch(.36 .13 258);border-color:oklch(.36 .13 258)}.rl .btn.go:active{background:oklch(.32 .12 258)}\n.rl kbd{font:inherit;font-size:.72rem;opacity:.75;margin-left:.4rem;letter-spacing:.02em}\n.rl button:focus-visible,.rl textarea:focus-visible,.rl input:focus-visible,.rl summary:focus-visible{outline:2px solid var(--ui);outline-offset:2px}.rl .bubble button:focus-visible{outline-color:#fff;outline-offset:-2px}.rl .btn.go:focus-visible{outline-offset:2px}\n.rl .rh textarea:focus-visible,.rl .note textarea:focus-visible,.rl .carry-item input:focus-visible{outline-offset:0;border-color:var(--ui)}\n.rl button:disabled{opacity:.5;cursor:default}\n.rl .main{display:flex;align-items:flex-start}\n.rl .desk{flex:1;min-width:0;padding:clamp(.75rem,3vw,2.2rem) clamp(.5rem,2vw,1.5rem) 8rem}\n.rl .stage{position:relative;display:grid;grid-template-columns:minmax(0,50rem) 17rem;gap:1.4rem;justify-content:center;align-items:start}\n.rl .doc{min-height:75vh;background:var(--paper);border:1px solid var(--line);box-shadow:0 1px 1px oklch(.3 .05 80/.06),0 18px 40px -22px oklch(.3 .05 80/.35);\n padding:clamp(1.4rem,5vw,4.2rem) clamp(1.2rem,5vw,4.4rem);outline:none;caret-color:var(--ins);\n font:1.0625rem/1.6 "Iowan Old Style",Charter,"Source Serif 4","Palatino Linotype",Georgia,serif;overflow-wrap:anywhere;color:oklch(.27 .015 70);font-kerning:normal;hanging-punctuation:first}\n.rl .doc>*{max-width:68ch;margin-left:auto;margin-right:auto}\n.rl .doc>:first-child{margin-top:0}\n.rl .doc h1,.rl .doc h2,.rl .doc h3,.rl .doc h4,.rl .doc h5,.rl .doc h6{font-family:"Avenir Next","Instrument Sans","Segoe UI",system-ui,sans-serif;line-height:1.25;margin:1.9em 0 .5em;font-weight:650;letter-spacing:-.015em;color:oklch(.2 .02 265)}\n.rl .doc h1{font-size:2rem}.rl .doc h2{font-size:1.5rem}.rl .doc h3{font-size:1.22rem}.rl .doc h4{font-size:1.05rem}.rl .doc h5{font-size:.95rem}\n.rl .doc h6{font-size:.74rem;text-transform:uppercase;letter-spacing:.09em;color:var(--mute);font-weight:600}\n.rl .doc p,.rl .doc ul,.rl .doc ol{margin-top:.9em;margin-bottom:.9em}\n.rl .doc ul,.rl .doc ol{padding-left:1.5em}.rl .doc li{margin:.3em 0}.rl .doc li>:is(ul,ol){margin:.3em 0}\n.rl .doc li::marker{color:var(--mute)}\n.rl .doc blockquote{margin:1.2em auto;padding:.1em 0 .1em 1.1em;border-left:3px solid var(--line);color:var(--mute)}\n.rl .doc hr{border:0;border-top:1px solid var(--line);margin:3em auto 0}\n.rl .doc [data-marker] h6{margin:.8em auto 1.4em}\n.rl .doc code{font:.88em ui-monospace,"SF Mono",Menlo,monospace;background:oklch(.95 .012 80);padding:.08em .32em;border-radius:3px}\n.rl .doc pre{background:oklch(.955 .012 80);padding:.85rem 1.1rem;overflow:auto;border-radius:6px;line-height:1.5;margin:1.2em auto;font-size:.92rem}\n.rl .doc pre code{background:none;padding:0}\n.rl .doc img{max-width:100%;height:auto}.rl .doc table{border-collapse:collapse;margin:1em auto;display:block;max-width:100%;overflow-x:auto}.rl .doc th,.rl .doc td{border:1px solid var(--line);padding:.35rem .7rem;text-align:left}\n.rl .doc ins{color:var(--ins);text-decoration:underline;text-decoration-thickness:1.5px;text-underline-offset:3px;background:oklch(.5 .19 258/.06)}\n.rl .doc del{color:var(--del);text-decoration:line-through;text-decoration-thickness:1.5px}\n.rl .doc ins.nl{white-space:pre}.rl .doc ins.nl::before{content:"\\\\00b6";font-size:.8em;opacity:.7;text-decoration:none}.rl .doc ins.nl::after{content:"\\\\200b"}\n.rl .doc .hot{background:oklch(.9 .12 90);outline:2px solid oklch(.9 .12 90);border-radius:2px}\n.rl .doc :is(p,h1,h2,h3,h4,h5,h6,pre):has(ins,del){position:relative}\n.rl .doc :is(p,h1,h2,h3,h4,h5,h6,pre):has(ins,del)::before{content:"";position:absolute;left:calc(-1*clamp(.7rem,2.6vw,2.4rem));top:.2em;bottom:.2em;width:2px;background:var(--del)}\n.rl .doc ::selection{background:oklch(.85 .08 258/.55)}\n::highlight(rl-comment){background:oklch(.93 .09 92/.75)}\n::highlight(rl-hot){background:oklch(.86 .15 85)}\n.rl .margin{position:relative;min-width:0}\n.rl .balloon{position:absolute;left:0;right:0;background:var(--cmt);border:1px solid var(--cmt-line);border-radius:4px;padding:.35rem .6rem .45rem;transition:top .2s cubic-bezier(.22,1,.36,1)}\n.rl .balloon.on,.rl .balloon.hot{border-color:oklch(.55 .15 75);box-shadow:0 6px 18px -8px oklch(.4 .1 75/.5)}\n.rl .balloon header{display:flex;justify-content:space-between;align-items:center;font-size:.68rem;font-weight:700;letter-spacing:.07em;text-transform:uppercase;color:oklch(.45 .08 75)}\n.rl .balloon header button{border:0;background:none;font-size:.72rem;text-transform:none;letter-spacing:0;font-weight:500;color:var(--mute);padding:.1rem .3rem;border-radius:3px}\n.rl .balloon header button:hover{color:var(--del);background:oklch(0 0 0/.05)}\n.rl .balloon textarea{display:block;width:100%;border:0;background:none;resize:none;font:inherit;font-size:.92rem;line-height:1.4;min-height:2.6em;padding:.15rem 0 0;color:var(--ink);overflow:hidden}\n.rl .balloon textarea:focus-visible{outline:none}.rl .balloon:focus-within{border-color:oklch(.55 .15 75)}\n.rl .lines{position:absolute;inset:0;width:100%;height:100%;pointer-events:none;overflow:visible;z-index:2}\n.rl .lines path{fill:none;stroke:oklch(.55 .15 75);stroke-width:1.6;stroke-dasharray:.1 4.5;stroke-linecap:round}\n.rl .pane{position:sticky;top:var(--bar);width:19.5rem;height:calc(100vh - var(--bar));display:flex;flex-direction:column;background:var(--chrome);border-left:1px solid var(--line);flex:none}\n.rl .pane h2{margin:0;padding:.9rem 1rem .6rem;font-size:.72rem;letter-spacing:.09em;text-transform:uppercase;color:var(--mute);display:flex;justify-content:space-between;align-items:center}\n.rl .chgs{flex:1;overflow:auto;list-style:none;margin:0;padding:0;border-top:1px solid var(--line)}\n.rl .chg{padding:.6rem 1rem;border-bottom:1px solid var(--line);display:grid;grid-template-columns:1fr auto;gap:.15rem .5rem;cursor:pointer}\n.rl .chg:hover{background:oklch(.95 .03 90)}.rl .chg:active{background:oklch(.93 .03 90)}\n.rl .chg .k{font-size:.68rem;font-weight:700;letter-spacing:.07em;text-transform:uppercase}\n.rl .chg.i .k{color:var(--ins)}.rl .chg.d .k{color:var(--del)}.rl .chg.c .k{color:oklch(.45 .12 75)}\n.rl .chg .t{grid-column:1/-1;font:.92rem/1.4 Charter,"Iowan Old Style",Georgia,serif;overflow-wrap:anywhere;display:-webkit-box;-webkit-line-clamp:3;-webkit-box-orient:vertical;overflow:hidden}\n.rl .chg.d .t{text-decoration:line-through;text-decoration-color:var(--del)}\n.rl .chg .q{grid-column:1/-1;font-size:.78rem;color:var(--mute);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}\n.rl .chg button{border:0;background:none;font-size:.78rem;color:var(--mute);padding:0 .3rem;border-radius:3px}.rl .chg button:hover{color:var(--del);text-decoration:underline}\n.rl .balloon .earlier{font-size:.78rem;line-height:1.35;color:var(--mute);margin:.25rem 0 .1rem;border-left:2px solid var(--cmt-line);padding-left:.45rem;overflow-wrap:anywhere}\n.rl .rs{border-bottom:1px solid var(--line);background:oklch(.962 .006 88)}\n.rl .rs summary{cursor:pointer;padding:.65rem 1rem;font-size:.72rem;font-weight:700;letter-spacing:.09em;text-transform:uppercase;color:var(--mute);list-style:none;display:flex;justify-content:space-between;align-items:center}.rl .rs summary:hover{color:var(--ink)}\n.rl .rs summary::-webkit-details-marker{display:none}\n.rl .rs summary::after{content:"\\\\25B8"}.rl .rs[open] summary::after{content:"\\\\25BE"}\n.rl .rh{padding:.5rem 1rem .6rem;border-top:1px solid var(--line);color:var(--mute);display:grid;gap:.15rem;cursor:default}\n.rl .rh:hover{background:oklch(.94 .02 90)}\n.rl .rh .k{font-size:.66rem;font-weight:700;letter-spacing:.07em;text-transform:uppercase;display:flex;justify-content:space-between}\n.rl .rh .q{font-size:.76rem;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}\n.rl .rh .t{font:.88rem/1.4 Charter,"Iowan Old Style",Georgia,serif;overflow-wrap:anywhere;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden}\n.rl .rh .act{display:flex;gap:.8rem;margin-top:.2rem}\n.rl .rh .act button{border:0;background:none;font-size:.78rem;color:var(--ui);padding:0}.rl .rh .act button:hover{text-decoration:underline}\n.rl .rh .go{justify-self:start;margin-top:.3rem;border:1px solid var(--ui);background:var(--ui);color:#fff;border-radius:6px;padding:.3rem .7rem;font-size:.8rem;transition:background-color .15s}.rl .rh .go:hover{background:oklch(.36 .13 258)}\n.rl .rh textarea{width:100%;min-height:3.2rem;resize:vertical;font:inherit;font-size:.88rem;border:1px solid var(--line);border-radius:4px;padding:.4rem;background:#fff;color:var(--ink);margin-top:.2rem}\n.rl .empty{padding:1rem;color:var(--mute);font-size:.88rem;line-height:1.5}\n.rl .note{border-top:1px solid var(--line);padding:.7rem 1rem 1rem}\n.rl .note label{display:block;font-size:.72rem;letter-spacing:.09em;text-transform:uppercase;color:var(--mute);margin-bottom:.35rem}\n.rl .note textarea{width:100%;min-height:5.5rem;resize:vertical;font:inherit;font-size:.92rem;border:1px solid var(--line);border-radius:4px;padding:.5rem;background:#fff;color:var(--ink)}\n.rl .toast{position:fixed;left:50%;bottom:1.5rem;transform:translateX(-50%);background:var(--ink);color:#fff;padding:.55rem .9rem;border-radius:6px;font-size:.88rem;z-index:50;max-width:calc(100vw - 2rem);text-align:center;box-shadow:0 8px 22px -8px oklch(.2 .03 265/.6)}\n.rl[data-view=final] .doc del,.rl[data-view=final] .balloon,.rl[data-view=final] .lines{display:none}\n.rl[data-view=final] .doc ins{color:inherit;text-decoration:none;background:none}\n.rl[data-view=final] .doc :is(p,h1,h2,h3,h4,h5,h6,pre)::before{display:none}\n@media(max-width:1279px){.rl .pane{position:fixed;right:0;top:var(--bar);height:auto;bottom:0;z-index:25;max-width:100%;box-shadow:-18px 0 30px -24px oklch(.3 .05 80/.5);transition:transform .25s cubic-bezier(.22,1,.36,1)}\n .rl .pane[data-open="0"]{transform:translateX(105%)}}\n@media(min-width:1280px){.rl .pane[data-open="0"]{display:none}}\n@media(max-width:899px){.rl .stage{grid-template-columns:minmax(0,1fr)}.rl .balloon{position:static;margin-top:.6rem}.rl .lines{display:none}\n .rl .bar{height:auto;min-height:var(--bar);flex-wrap:wrap;gap:.35rem;padding:.35rem .5rem;overflow-x:hidden}.rl .bar .sp{display:none}.rl .brand span,.rl kbd,.rl .count{display:none}.rl .bar .btn{padding:0 .6rem}.rl .carry-item{flex-wrap:wrap}.rl .carry-item input{flex:1 1 10rem;width:auto}.rl .sources[open] .source-list{position:fixed;top:auto;left:.5rem;right:.5rem;width:auto;min-width:0;max-width:none;max-height:60vh}.rl .main{display:block}.rl .carry-sources{width:auto;max-height:35vh;flex-direction:row;border-right:0;border-bottom:1px solid var(--line)}.rl .carry-source{flex:1;min-width:14rem;max-height:35vh;overflow:auto}.rl .doc{width:100%;min-width:0}.rl .pane{top:0}}\n.rl .bubble,.rl .tip{position:fixed;z-index:40;left:0;top:0;background:var(--ink);color:#fff;border-radius:6px;opacity:0;visibility:hidden;pointer-events:none;\n transform:translateY(var(--dy,4px));transition:opacity .16s cubic-bezier(.165,.84,.44,1),transform .16s cubic-bezier(.165,.84,.44,1),visibility 0s .16s}\n.rl .bubble.on,.rl .tip.on{opacity:1;visibility:visible;transform:none;transition-delay:0s}\n.rl .bubble{display:flex;gap:1px;padding:3px;box-shadow:0 8px 22px -8px oklch(.2 .03 265/.6)}\n.rl .bubble.on{pointer-events:auto}.rl .bubble[data-side=below]{--dy:-4px}\n.rl .bubble button{display:flex;align-items:center;gap:.35rem;border:0;background:none;color:#fff;border-radius:4px;padding:.32rem .6rem;font-size:.82rem}\n.rl .bubble button:hover{background:oklch(1 0 0/.14)}.rl .bubble button:active{background:oklch(1 0 0/.22)}.rl .bubble button[aria-disabled=true]{opacity:.4;cursor:default}.rl .bubble button[aria-disabled=true]:hover{background:none}\n.rl .bubble svg{width:14px;height:14px;fill:none;stroke:currentColor;stroke-width:1.7;stroke-linecap:round;stroke-linejoin:round}\n.rl .tip{z-index:60;padding:.3rem .5rem;font-size:.78rem;line-height:1.3;white-space:nowrap;max-width:min(20rem,calc(100vw - 1rem))}\n.rl .tip kbd{opacity:.7;margin-left:.5rem;font-size:.74rem}\n@media(prefers-color-scheme:dark){.rl.carry-active{--desk:oklch(.2 .01 265);--paper:oklch(.25 .01 265);--ink:oklch(.92 .01 265);--mute:oklch(.7 .02 265);--line:oklch(.4 .01 265);--chrome:oklch(.28 .01 265);--ui:oklch(.55 .13 258);--ins:oklch(.7 .16 258);--del:oklch(.68 .17 25);--cmt:oklch(.31 .04 88);--cmt-line:oklch(.62 .12 82)}.rl.carry-active .seg,.rl.carry-active .btn,.rl.carry-active .sources summary,.rl.carry-active .rh textarea,.rl.carry-active .note textarea{background:var(--paper);color:var(--ink)}.rl.carry-active .doc{color:var(--ink)}.rl.carry-active .doc :is(h1,h2,h3,h4,h5,h6){color:var(--ink)}.rl.carry-active .carry-item input{background:var(--paper);color:var(--ink);border:1px solid var(--line)}.rl.carry-active .source-list label:hover{background:oklch(.34 .03 90)}}\n@media(prefers-reduced-motion:reduce){.rl *{transition:none!important;scroll-behavior:auto!important}}\n`;\nfunction mount(el, { markdown, history = [], responses = [], selectedResponseIds, carryEnabled = false, onSubmit, onCancel, onShare }) {\n  let disposed = false;\n  const listenerController = new AbortController(), signal = listenerController.signal;\n  const listenGlobal = (target, type, fn, options = {}) => target.addEventListener(type, fn, { ...options, signal });\n  const highlightNames = ["rl-comment", "rl-hot", "rl-carry"];\n  const highlightRegistry = globalThis.CSS?.highlights;\n  const priorHighlights = new Map(highlightNames.map((name) => [name, highlightRegistry?.get(name)]));\n  const ownHighlights = /* @__PURE__ */ new Map();\n  const setHighlight = (name, highlight) => {\n    if (!highlightRegistry) return;\n    ownHighlights.set(name, highlight);\n    highlightRegistry.set(name, highlight);\n  };\n  const mod = /Mac|iPhone|iPad/.test(navigator.platform) ? "\\u2318" : "Ctrl+";\n  const alt = /Mac/.test(navigator.platform) ? "\\u2325" : "Alt+";\n  const shareButton = onShare ? \'<button class="btn share" data-tip="Share the Payload with another app">Share Payload\\u2026</button>\' : "";\n  el.innerHTML = `<div class="rl" data-view="all"><style>${CSS_TEXT}</style>\n    <div class="bar"><div class="brand"><i></i><span>Redline</span></div>\n      <div class="seg" role="group" aria-label="Markup view"><button data-v="all" aria-pressed="true" data-tip="Show tracked changes and comments">All Markup</button><button data-v="final" aria-pressed="false" data-tip="Preview the text with all changes applied">No Markup</button></div>\n      <button class="btn cm" data-tip="Comment on selection \\u2014 ${mod}${alt}M">Comment<kbd>${mod}${alt}M</kbd></button>\n      <button class="btn st" data-tip="Strike through \\u2014 ${mod}\\u21E7X">Strike<kbd>${mod}\\u21E7X</kbd></button>\n      <div class="carry-mode" role="group" aria-label="Review mode" hidden><button type="button" data-mode="carry" aria-pressed="true">Carry</button><button type="button" data-mode="concat" aria-pressed="false">Concat</button></div>\n      <button type="button" class="btn carry-start" hidden>Carry selected text</button>\n      <details class="sources"><summary>Responses</summary><div class="source-list"></div></details><span class="sp"></span><span class="count"></span>\n      <button class="btn ghost tg" data-tip="Show or hide the Changes pane">Changes</button><button class="btn ghost cancel" data-tip="Discard this review and close">Cancel</button>\n      ${shareButton}<button class="btn go send" data-tip="Send review to the agent \\u2014 ${mod}\\u21B5">Send review<kbd>${mod}\\u21B5</kbd></button></div>\n    <div class="carry-list" aria-label="Carries"></div><div class="main"><div class="carry-sources" hidden aria-label="Earlier Responses"></div><div class="desk"><div class="stage">\n      <div class="doc" contenteditable="true" spellcheck="false" role="textbox" aria-multiline="true" aria-label="Document, track changes on"></div>\n      <div class="margin"></div><svg class="lines"></svg></div></div>\n      <div class="bubble" role="toolbar" aria-label="Selection actions">\n        <button type="button" tabindex="-1" class="bst" data-tip="Strike through \\u2014 ${mod}\\u21E7X"><svg viewBox="0 0 16 16"><path d="M2 8h12M10.5 4.5C10 3.3 9 3 8 3 6.5 3 5.5 3.8 5.5 4.8M5.5 11.2C6 12.4 7 13 8.2 13c1.5 0 2.5-.8 2.5-1.8"/></svg>Strike</button>\n        <button type="button" tabindex="-1" class="bcm" data-tip="Comment on selection \\u2014 ${mod}${alt}M"><svg viewBox="0 0 16 16"><path d="M2.5 3.5h11v7h-6l-3 2.5v-2.5h-2z"/></svg>Comment</button>\n        <button type="button" tabindex="-1" class="brp" data-tip="Keep selection, then type to replace it"><svg viewBox="0 0 16 16"><path d="M3 11.5l.5-2.5 6.5-6.5 2 2-6.5 6.5zM9 3.5l2 2M8 14h5"/></svg>Replace</button></div>\n      <div class="tip" id="rl-tip" role="tooltip"></div>\n      <aside class="pane"><h2><span>Changes</span><span class="n"></span></h2><ol class="chgs"></ol>\n        <div class="note"><label for="rl-note">Overall note</label><textarea id="rl-note" placeholder="Anything general for the agent\\u2026"></textarea></div></aside></div></div>`;\n  const $ = (c) => el.querySelector(c);\n  const root = $(".rl"), doc = $(".doc"), margin = $(".margin"), svg = $(".lines"), stage = $(".stage"), pane = $(".pane"), chgs = $(".chgs");\n  const sources = responses.slice();\n  const chosen = new Set(selectedResponseIds ?? (sources.length ? [sources.at(-1).id] : []));\n  let mode = carryEnabled && chosen.size > 1 ? "carry" : "concat", carryModeChosen = false, carries = [], pendingCarry = null;\n  const selectedSources = () => sources.filter(({ id }) => chosen.has(id));\n  const compose = () => selectDraft(sources, [...chosen], mode);\n  const setChosen = (ids) => {\n    chosen.clear();\n    ids.forEach((id) => chosen.add(id));\n  };\n  let activeDraft = sources.length ? compose() : null;\n  let responseIds = activeDraft ? mode === "carry" ? [...chosen] : activeDraft.sections.map((s) => s.id) : [];\n  if (activeDraft) markdown = activeDraft.markdown;\n  renderSources(root, sources, chosen);\n  const carryMode = $(".carry-mode"), carrySources = $(".carry-sources"), carryList = $(".carry-list");\n  const activeCarries = () => {\n    const selected = selectedSources(), canvas = selected.at(-1);\n    return mode === "carry" && canvas ? carries.map((carry, index) => ({ carry, index })).filter(({ carry }) => carry.targetResponseId === canvas.id && selected.some((response) => response.id === carry.sourceId && response.number < canvas.number)) : [];\n  };\n  const renderCarrySources = () => {\n    const selected = selectedSources();\n    root.classList.toggle("carry-active", carryEnabled && mode === "carry" && selected.length > 1);\n    carryMode.hidden = !carryEnabled || selected.length < 2;\n    if (!carryEnabled || selected.length < 2) mode = "concat";\n    root.querySelector(".carry-start").hidden = mode !== "carry" || selected.length < 2;\n    for (const button of carryMode.querySelectorAll("button")) button.setAttribute("aria-pressed", String(button.dataset.mode === mode));\n    carrySources.hidden = mode !== "carry" || selected.length < 2;\n    carrySources.replaceChildren();\n    if (mode === "carry" && carryEnabled) for (const response of selected.slice(0, -1)) {\n      const section = document.createElement("section");\n      section.className = "carry-source";\n      section.dataset.sourceResponse = response.number;\n      const title = document.createElement("h3");\n      title.textContent = `Response ${response.number} \\xB7 source`;\n      section.append(title);\n      section.insertAdjacentHTML("beforeend", render(response.text));\n      carrySources.append(section);\n    }\n    const visible = activeCarries();\n    carryList.replaceChildren();\n    carryList.hidden = !visible.length;\n    visible.forEach(({ carry, index }) => {\n      const item = document.createElement("div");\n      item.className = "carry-item";\n      const label = document.createElement("span");\n      label.textContent = `Response ${carry.source.response}: \\u201C${carry.source.anchor.quote}\\u201D`;\n      const note = document.createElement("input");\n      note.placeholder = "Optional note";\n      note.setAttribute("aria-label", "Carry note");\n      note.value = carry.text;\n      note.oninput = () => {\n        carry.text = note.value;\n      };\n      const remove = document.createElement("button");\n      remove.type = "button";\n      remove.textContent = "Remove";\n      remove.className = "btn";\n      remove.setAttribute("aria-label", `Remove carry from Response ${carry.source.response}`);\n      remove.onclick = () => {\n        carries.splice(index, 1);\n        renderCarrySources();\n      };\n      item.append(label, note, remove);\n      carryList.append(item);\n    });\n    if (highlightRegistry) setHighlight("rl-carry", new Highlight(...visible.flatMap(({ carry }) => offsetsToRanges(doc, carry.start, carry.end))));\n    const canvas = $(".stage"), box = canvas.getBoundingClientRect();\n    canvas.querySelectorAll(".carry-marker").forEach((marker) => marker.remove());\n    visible.forEach(({ carry }) => {\n      const span2 = [...doc.querySelectorAll("[data-s]")].find((node) => spanStart(node) <= carry.start && spanEnd(node) >= carry.start);\n      if (!span2) return;\n      const range = document.createRange();\n      range.setStart(span2.firstChild, carry.start - spanStart(span2));\n      range.collapse(true);\n      const rect = range.getBoundingClientRect();\n      if (!rect.height) return;\n      const marker = document.createElement("span");\n      marker.className = "carry-marker";\n      marker.dataset.response = `R${carry.source.response}`;\n      marker.setAttribute("aria-label", `Carry from Response ${carry.source.response} at Canvas target`);\n      marker.style.left = `${rect.left - box.left}px`;\n      marker.style.top = `${rect.top - box.top}px`;\n      marker.style.height = `${rect.height}px`;\n      canvas.append(marker);\n    });\n  };\n  renderCarrySources();\n  const sourceNodes = /* @__PURE__ */ new Map();\n  if (activeDraft) renderDraft(doc, activeDraft, sourceNodes);\n  else doc.innerHTML = render(markdown);\n  const stashedComments = /* @__PURE__ */ new Map();\n  let hist = anchorHistory(history, markdown);\n  const noting = /* @__PURE__ */ new Set(), drafts = /* @__PURE__ */ new Map();\n  let comments = [], seq = 0, view = "all", hotEls = [], lastRange = null;\n  pane.dataset.open = innerWidth >= 1280 ? "1" : "0";\n  const past = [], redo = [];\n  let lastKind = "", lastT = 0;\n  const pathOf = (n) => {\n    const p = [];\n    for (; n && n !== doc; n = n.parentNode) p.unshift([...n.parentNode.childNodes].indexOf(n));\n    return p;\n  };\n  const nodeAt = (p) => p.reduce((n, i) => n?.childNodes[i], doc);\n  const snap = () => {\n    const r = getSelection().rangeCount && getSelection().getRangeAt(0);\n    return { html: doc.innerHTML, comments: comments.map((c) => ({ ...c })), caret: r && doc.contains(r.startContainer) ? { p: pathOf(r.startContainer), o: r.startOffset } : null };\n  };\n  const checkpoint = (kind) => {\n    const now = Date.now();\n    if (kind !== "op" && kind === lastKind && now - lastT < 1200) {\n      lastT = now;\n      return;\n    }\n    past.push(snap());\n    if (past.length > 300) past.shift();\n    redo.length = 0;\n    lastKind = kind;\n    lastT = now;\n  };\n  const restore = (s) => {\n    doc.innerHTML = s.html;\n    sourceNodes.clear();\n    for (const node of doc.children) if (node.dataset.response) sourceNodes.set(node.dataset.response, node);\n    const cur = new Map(comments.map((c) => [c.id, c.text]));\n    comments = s.comments.map((c) => ({ ...c, text: cur.get(c.id) ?? c.text }));\n    const n = s.caret && nodeAt(s.caret.p);\n    if (n) try {\n      setCaret({ n, o: s.caret.o });\n    } catch {\n    }\n    lastKind = "";\n    refresh(true);\n  };\n  const undo = () => {\n    if (!past.length) return;\n    redo.push(snap());\n    restore(past.pop());\n  };\n  const redoFn = () => {\n    if (!redo.length) return;\n    past.push(snap());\n    restore(redo.pop());\n  };\n  const toast = (msg) => {\n    const t = document.createElement("div");\n    t.className = "toast";\n    t.textContent = msg;\n    root.append(t);\n    setTimeout(() => t.remove(), 2200);\n  };\n  const editor = mountTrackedEditor(doc, {\n    view: () => view,\n    checkpoint,\n    resetKind: () => {\n      lastKind = "";\n    },\n    undo,\n    redo: redoFn,\n    getLastRange: () => lastRange,\n    refresh,\n    toast\n  }, signal);\n  const { selRange, unitsIn, strike } = editor;\n  listenGlobal(doc, "selectionchange", () => {\n    const range = selRange();\n    if (range) lastRange = range.cloneRange();\n  });\n  function addComment() {\n    const sr = selRange() ?? lastRange, o = sr && selectionOffsets(sr, doc);\n    if (!o) return toast("Select some of the original text first");\n    checkpoint("op");\n    const c = { id: ++seq, start: o[0], end: o[1], text: "" };\n    comments.push(c);\n    refresh(true);\n    margin.querySelector(`[data-id="${c.id}"] textarea`)?.focus();\n  }\n  const rngs = (c) => c?.start == null ? [] : offsetsToRanges(doc, c.start, c.end);\n  const cget = (id) => comments.find((c) => c.id === id);\n  function makeBalloon(c) {\n    const b = document.createElement("div");\n    b.className = "balloon";\n    b.dataset.id = c.id;\n    b.innerHTML = \'<header><span></span><button type="button"></button></header><div class="earlier" hidden></div><textarea rows="1" aria-label="Comment"></textarea>\';\n    const ta = b.querySelector("textarea");\n    ta.value = c.text;\n    b.querySelector("header span").textContent = c.hist ? "Reopened" + (c.start == null ? " \\xB7 unanchored" : "") : "Comment";\n    b.querySelector("header button").textContent = c.hist ? "Resolve" : "Delete";\n    b.querySelector("header button").dataset.tip = c.hist ? "Resolve this note (not sent)" : "Delete this comment";\n    ta.placeholder = c.hist ? "Add a note (optional)\\u2026" : "Write a comment\\u2026";\n    if (c.hist) {\n      const e = b.querySelector(".earlier");\n      e.hidden = false;\n      e.textContent = [c.hist.text, ...c.hist.replies].join(" \\u2192 ");\n    }\n    const grow = () => {\n      ta.style.height = "auto";\n      ta.style.height = ta.scrollHeight + "px";\n    };\n    ta.oninput = () => {\n      const x = cget(c.id);\n      if (x) x.text = ta.value;\n      grow();\n      layout();\n      renderPane();\n    };\n    ta.onfocus = () => {\n      b.classList.add("on");\n      setHot(cget(c.id));\n    };\n    ta.onblur = () => {\n      b.classList.remove("on");\n      setHot(null);\n      if (!ta.value.trim() && cget(c.id) && !c.hist) removeComment(c.id, false);\n    };\n    ta.onkeydown = (e) => {\n      if (e.key === "Escape") ta.blur();\n    };\n    b.querySelector("button").onmousedown = (e) => e.preventDefault();\n    b.querySelector("button").onclick = () => removeComment(c.id, true);\n    b.grow = grow;\n    return b;\n  }\n  function removeComment(id, track) {\n    if (track) checkpoint("op");\n    stashedComments.delete(id);\n    comments = comments.filter((c) => c.id !== id);\n    refresh(true);\n  }\n  const { syncBalloons, layout } = mountCommentLayout(doc, margin, svg, stage, {\n    comments: () => comments,\n    view: () => view,\n    rngs,\n    findComment: cget,\n    makeBalloon\n  });\n  function setHot(c, els = []) {\n    hotEls.forEach((x) => x.classList.remove("hot"));\n    hotEls = els;\n    els.forEach((x) => x.classList.add("hot"));\n    margin.querySelectorAll(".balloon.hot").forEach((b) => b.classList.remove("hot"));\n    if (c) margin.querySelector(`[data-id="${c.id}"]`)?.classList.add("hot");\n    if (highlightRegistry) setHighlight("rl-hot", new Highlight(...c ? rngs(c) : []));\n  }\n  function reject(g) {\n    checkpoint("op");\n    for (const e of g.els) {\n      if (g.tag === "DEL") e.replaceWith(...e.childNodes);\n      else e.remove();\n    }\n    refresh(true);\n  }\n  function reopen(h, reply = "") {\n    if (threadIsOpen(h)) return;\n    checkpoint("op");\n    noting.delete(h.id);\n    drafts.delete(h.id);\n    const c = { id: ++seq, start: h.pos?.start ?? null, end: h.pos?.end ?? null, text: reply, hist: h };\n    comments.push(c);\n    refresh(true);\n    margin.querySelector(`[data-id="${c.id}"] textarea`)?.focus();\n  }\n  function threadIsOpen(h) {\n    return comments.some((c) => c.hist?.id === h.id) || [...stashedComments.values()].some(({ comment }) => comment.hist?.id === h.id);\n  }\n  const { render: renderPane } = mountChangeList(root, doc, chgs, margin, {\n    comments: () => comments,\n    history: () => hist,\n    markdown: () => markdown,\n    rngs,\n    removeComment,\n    reject,\n    setHot,\n    threadIsOpen,\n    reopen,\n    noting,\n    drafts,\n    mod,\n    alt\n  });\n  function highlights() {\n    if (!highlightRegistry) return;\n    setHighlight("rl-comment", new Highlight(...view === "all" ? comments.flatMap((c) => rngs(c)) : []));\n  }\n  function refresh(balloons) {\n    if (balloons) syncBalloons();\n    tipHide();\n    renderPane();\n    highlights();\n    layout();\n  }\n  function rebuildDraft() {\n    const previous = activeDraft, next = compose();\n    comments = comments.flatMap((comment) => {\n      const mapped = remapComment(comment, previous.sections, next.sections);\n      if (mapped.status === "hidden") {\n        stashedComments.set(comment.id, mapped.saved);\n        return [];\n      }\n      return [mapped.comment];\n    });\n    for (const [id, saved] of stashedComments) {\n      const start = next.sections.find((section) => section.id === saved.startId);\n      const end = next.sections.find((section) => section.id === saved.endId);\n      if (start && end) {\n        comments.push({ ...saved.comment, start: start.start + saved.startOffset, end: end.start + saved.endOffset });\n        stashedComments.delete(id);\n      }\n    }\n    activeDraft = next;\n    markdown = next.markdown;\n    responseIds = next.sections.map((section) => section.id);\n    if (mode === "carry") responseIds = [...chosen];\n    setHot(null);\n    lastRange = null;\n    renderDraft(doc, next, sourceNodes);\n    renderCarrySources();\n    past.length = redo.length = 0;\n    lastKind = "";\n    hist = anchorHistory(history, markdown);\n    refresh(true);\n  }\n  $(".source-list").addEventListener("change", () => {\n    const checked = [...$(".source-list").querySelectorAll("input:checked")];\n    if (!checked.length) {\n      checked.push($(".source-list input"));\n      checked[0].checked = true;\n    }\n    setChosen(checked.map((input) => sources[Number(input.dataset.responseIndex)].id));\n    if (chosen.size < 2 || !carryEnabled) {\n      mode = "concat";\n      carryModeChosen = false;\n    } else if (!carryModeChosen) mode = "carry";\n    pendingCarry = null;\n    rebuildDraft();\n  }, { signal });\n  carryMode.addEventListener("click", (event) => {\n    const button = event.target.closest("button[data-mode]");\n    if (!button) return;\n    mode = button.dataset.mode;\n    carryModeChosen = true;\n    rebuildDraft();\n    pendingCarry = null;\n  }, { signal });\n  const selectionAnchor = (range, pane2) => {\n    const offsets = selectionOffsets(range, pane2);\n    if (!offsets) return null;\n    const [start, end] = offsets, text = sources.find((item) => String(item.number) === pane2.dataset.sourceResponse)?.text ?? "", quote = text.slice(start, end);\n    return { quote, before: text.slice(Math.max(0, start - 32), start), after: text.slice(end, end + 32), start, end };\n  };\n  const startCarry = () => {\n    const selection = getSelection(), range = selection.rangeCount ? selection.getRangeAt(0) : null;\n    const sourcePane = range?.startContainer.parentElement?.closest(".carry-source");\n    const response = sourcePane && sources.find((item) => String(item.number) === sourcePane.dataset.sourceResponse);\n    const anchor = response && selectionAnchor(range, sourcePane);\n    if (!anchor?.quote) return toast("Select text in an earlier Response first");\n    pendingCarry = { response: response.number, anchor };\n    toast(`Carry from Response ${response.number}: click a target in the Canvas`);\n  };\n  root.addEventListener("click", (event) => {\n    if (event.target.closest(".carry-start")) startCarry();\n  }, { signal });\n  root.addEventListener("pointerdown", (event) => {\n    if (event.target.closest(".carry-start")) event.preventDefault();\n  }, { signal });\n  doc.addEventListener("click", (event) => {\n    if (!pendingCarry) return;\n    const range = selRange(), offsets = range ? selectionOffsets(range, doc) : null;\n    const start = offsets?.[0] ?? caretOffset(range, doc);\n    if (start == null) return;\n    const end = offsets?.[1] ?? start, quote = markdown.slice(start, end);\n    const canvas = selectedSources().at(-1);\n    if (mode !== "carry" || !canvas) return;\n    carries.push({\n      op: "carry",\n      source: pendingCarry,\n      sourceId: sources.find((response) => response.number === pendingCarry.response)?.id,\n      targetResponseId: canvas.id,\n      start,\n      end,\n      anchor: { quote, before: markdown.slice(Math.max(0, start - 32), start), after: markdown.slice(end, end + 32), start, end },\n      text: ""\n    });\n    pendingCarry = null;\n    renderCarrySources();\n    event.preventDefault();\n  }, { signal });\n  listenGlobal(root, "keydown", (event) => {\n    if ((event.metaKey || event.ctrlKey) && event.shiftKey && event.key.toLowerCase() === "c" && mode === "carry") {\n      event.preventDefault();\n      startCarry();\n    }\n  });\n  const review = () => {\n    const result = surfaceReview(markdown, doc, comments, $("#rl-note").value.trim(), responseIds);\n    result.redlines.push(...activeCarries().map(({ carry }) => carry));\n    result.mode = mode;\n    return result;\n  };\n  const send = () => onSubmit(review());\n  wireReviewControls(root, doc, {\n    send,\n    cancel: () => onCancel?.(),\n    share: onShare && (() => onShare(review())),\n    togglePane: () => {\n      pane.dataset.open = pane.dataset.open === "1" ? "0" : "1";\n      setTimeout(layout, 0);\n    },\n    addComment,\n    strike,\n    undo,\n    redo: redoFn,\n    setView: (next, button) => {\n      view = next;\n      root.dataset.view = view;\n      doc.contentEditable = view === "all";\n      root.querySelectorAll(".seg button").forEach((x) => x.setAttribute("aria-pressed", x === button));\n      highlights();\n      layout();\n    }\n  }, signal);\n  const tipHide = mountTooltips(root, $(".tip"), signal);\n  const selectionBubble = mountSelectionBubble(\n    root,\n    doc,\n    $(".bubble"),\n    $(".bar"),\n    { mod, selRange, unitsIn, strike, addComment, toast, tipHide },\n    signal\n  );\n  const resizeObserver = new ResizeObserver(() => {\n    if (!disposed) layout();\n  });\n  resizeObserver.observe(doc);\n  listenGlobal(window, "resize", layout);\n  document.fonts?.ready.then(() => {\n    if (!disposed) layout();\n  });\n  refresh(true);\n  doc.focus({ preventScroll: true });\n  const dispose = () => {\n    if (disposed) return;\n    disposed = true;\n    listenerController.abort();\n    resizeObserver.disconnect();\n    selectionBubble.dispose();\n    if (highlightRegistry) {\n      for (const [name, highlight] of ownHighlights)\n        if (highlightRegistry.get(name) === highlight) {\n          const prior = priorHighlights.get(name);\n          prior ? highlightRegistry.set(name, prior) : highlightRegistry.delete(name);\n        }\n    }\n  };\n  const addResponse = (text) => {\n    if (disposed || typeof text !== "string" || !text.trim()) return sources.slice();\n    const response = responseFromText(text, sources.length);\n    while (sources.some(({ id }) => id === response.id)) response.id++;\n    sources.push(response);\n    setChosen([...chosen, response.id]);\n    if (carryEnabled && chosen.size > 1 && !carryModeChosen) mode = "carry";\n    renderSources(root, sources, chosen);\n    rebuildDraft();\n    return sources.slice();\n  };\n  return { dispose, addResponse };\n}\nexport {\n  bubblePos,\n  domSegments,\n  mount,\n  selectionOffsets\n};\n' };
var asset = (n) => {
  if (!(n in m)) throw new Error(n);
  return Buffer.from(m[n]);
};

// src/review-server.js
import { spawn } from "node:child_process";
import { domainToASCII } from "node:url";
import { randomBytes as randomBytes2 } from "node:crypto";
import { resolve as resolve2 } from "node:path";

// src/transcript.js
import { readFileSync as readFileSync2, readdirSync, statSync, realpathSync } from "node:fs";
import { homedir as homedir2 } from "node:os";
import { join as join2, basename, resolve } from "node:path";

// src/core/anchor.js
var anchorOf = ({ anchor, quote, before, after } = {}) => {
  const value = anchor ?? { quote, before, after };
  return { quote: value.quote ?? "", before: value.before ?? "", after: value.after ?? "" };
};
function resolveAnchor(md, r) {
  const { quote: q, before: b, after: a } = anchorOf(r);
  const ok = (s, e) => s >= 0 && e <= md.length && s <= e;
  if (ok(r.start, r.end) && md.slice(r.start, r.end) === q && (r.op !== "insert" || !(b || a) || md.slice(0, r.start).endsWith(b) && md.startsWith(a, r.end))) return { start: r.start, end: r.end };
  if (r.op === "insert" && !q) {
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

// src/core/serialize.js
var NO_CHANGES = "NO_CHANGES";
var LEGEND = `Legend (CriticMarkup): {--x--} delete x; {~~x~>y~~} replace x with y; {++y++} insert y; {==x==}{>>c<<} comment c on x; {--x--}{>>c<<} delete x, with reason c. A comment starting "[reopened]" revives an earlier-round comment (earlier: its text and replies; new: the reviewer's latest note).`;
function serialize(markdown, redlines = [], note = "", omitted = []) {
  note = note.trim();
  if (!redlines.length && !note && !omitted.length) return NO_CHANGES;
  const lost = [];
  redlines = redlines.flatMap((r) => {
    const p = r.op === "carry" && r.anchor ? resolveAnchor(markdown, r) : r.op === "carry" && Number.isSafeInteger(r.start) && Number.isSafeInteger(r.end) && r.start >= 0 && r.end >= r.start && r.end <= markdown.length ? { start: r.start, end: r.end } : resolveAnchor(markdown, r);
    if (p) return [{ ...r, ...p }];
    lost.push(r);
    return [];
  });
  const sorted = redlines.map((r, order) => ({ ...r, order }));
  for (let i = 1; i < sorted.length; i++)
    for (let j = 0; j < i; j++)
      if (sorted[i].op !== "carry" && sorted[j].op !== "carry" && sorted[i].start < sorted[j].end && sorted[j].start < sorted[i].end) throw new Error("overlapping redlines");
  const events = /* @__PURE__ */ new Map(), suppressed = [...omitted];
  const eventAt = (offset) => {
    if (!events.has(offset)) events.set(offset, { open: [], close: [], point: [], after: [] });
    return events.get(offset);
  };
  const selectedCarries = sorted.filter((r) => r.op === "carry" && r.start !== r.end);
  for (const r of sorted) {
    const t = r.text ?? "", source = r.source, carried = source?.anchor?.quote, point = eventAt(r.start);
    if (r.op === "carry" && (typeof carried !== "string" || !Number.isSafeInteger(source.response) || source.response < 1)) throw new Error("unknown op carry");
    if (r.start === r.end) {
      point.point.push({ order: r.order, op: r.op, text: r.op === "carry" ? `{++[carried from Response ${source.response}] "${carried}"++}${t ? `{>>${t}<<}` : ""}` : { delete: `{----}${t ? `{>>${t}<<}` : ""}`, replace: `{~~~>${t}~~}`, insert: `{++${t}++}`, comment: `{====}{>>${t}<<}` }[r.op] });
      if (point.point.at(-1).text === void 0) throw new Error(`unknown op ${r.op}`);
      continue;
    }
    let open, close, after = "";
    if (r.op === "delete") {
      open = "{--";
      close = `--}${t ? `{>>${t}<<}` : ""}`;
    } else if (r.op === "replace") {
      open = "{~~";
      close = `~>${t}~~}`;
    } else if (r.op === "insert") {
      open = `{++${t}++}`;
      close = "";
      suppressed.push(r);
    } else if (r.op === "comment") {
      open = "{==";
      close = `==}{>>${t}<<}`;
    } else if (r.op === "carry") {
      const sameTarget = sorted.some((x) => x !== r && x.start === r.start && x.end === r.end);
      const earlierCarry = selectedCarries.some((x) => x !== r && x.start === r.start && x.end === r.end && x.order < r.order);
      open = sameTarget && (earlierCarry || sorted.some((x) => x.op === "comment" && x.start === r.start && x.end === r.end)) ? "" : "{==";
      const annotation = `{>>merge with carried from Response ${source.response}: "${carried}"<<}${t ? `{>>${t}<<}` : ""}`;
      close = `${open ? "==}" : ""}${sameTarget ? "" : annotation}`;
      if (sameTarget) after = annotation;
    } else throw new Error(`unknown op ${r.op}`);
    point.open.push({ start: r.start, end: r.end, order: r.order, text: open });
    eventAt(r.end).close.push({ start: r.start, order: r.order, text: close });
    if (after) eventAt(r.end).after.push({ order: r.order, text: after });
  }
  const masked = suppressed.sort((a, b) => a.start - b.start || a.end - b.end).reduce((ranges, r) => {
    const last = ranges.at(-1);
    if (last && r.start <= last.end) last.end = Math.max(last.end, r.end);
    else ranges.push({ start: r.start, end: r.end });
    return ranges;
  }, []);
  const offsets = [.../* @__PURE__ */ new Set([...events.keys(), ...masked.flatMap((r) => [r.start, r.end])])].sort((a, b) => a - b);
  let out = "", cursor = 0, maskIndex = 0;
  for (const offset of offsets) {
    while (maskIndex < masked.length && masked[maskIndex].end <= cursor) maskIndex++;
    if (cursor < offset && !(masked[maskIndex]?.start <= cursor && offset <= masked[maskIndex]?.end)) out += markdown.slice(cursor, offset);
    const e = events.get(offset);
    if (e) {
      e.close.sort((a, b) => b.start - a.start || b.order - a.order);
      e.point.sort((a, b) => a.op === "carry" && b.op === "carry" ? a.order - b.order : a.op === "carry" ? -1 : b.op === "carry" ? 1 : b.order - a.order);
      e.open.sort((a, b) => b.end - a.end || a.order - b.order);
      out += e.close.map((x) => x.text).join("") + e.after.sort((a, b) => a.order - b.order).map((x) => x.text).join("") + e.point.map((x) => x.text).join("") + e.open.map((x) => x.text).join("");
    }
    cursor = offset;
  }
  if (cursor < markdown.length) out += markdown.slice(cursor);
  if (lost.length)
    out += `

Unanchored:
${lost.map((r) => `- > ${anchorOf(r).quote.replace(/\n/g, " ")} \u2014 ${r.text ?? `(${r.op})`}`).join("\n")}`;
  const legend = redlines.some((r) => r.op === "carry") ? LEGEND.replace(". A comment", "; carry brings earlier Response text to the Canvas. A comment") : LEGEND;
  return `${legend}

${out}${note ? `

Note: ${note}
` : ""}`;
}
function reopenedText(h, reply = "") {
  const q = (s) => `"${s.replace(/\s+/g, " ")}"`;
  const earlier = [h.text, ...h.replies ?? []].map(q).join(" \u2192 ");
  return `[reopened] earlier: ${earlier}${reply.trim() ? ` \u2014 new: ${q(reply.trim())}` : ""}`;
}

// src/core/render.js
var esc = (s) => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");
var span = (text, base) => text ? `<span data-s="${base}" data-e="${base + text.length}">${esc(text)}</span>` : "";
function inline(text, base) {
  let out = "", last = 0, m2;
  const re = /`([^`]+)`|\*\*(.+?)\*\*|\*(.+?)\*|\[([^\]]+)\]\(([^)\s]+)\)/g;
  while (m2 = re.exec(text)) {
    out += span(text.slice(last, m2.index), base + last);
    if (m2[1] !== void 0) out += `<code>${span(m2[1], base + m2.index + 1)}</code>`;
    else if (m2[2] !== void 0) out += `<strong>${inline(m2[2], base + m2.index + 2)}</strong>`;
    else if (m2[3] !== void 0) out += `<em>${inline(m2[3], base + m2.index + 1)}</em>`;
    else if (/^(https?:|mailto:|[^:]*$)/.test(m2[5])) out += `<a href="${esc(m2[5]).replace(/"/g, "&quot;")}" target="_blank" rel="noopener">${inline(m2[4], base + m2.index + 1)}</a>`;
    else out += span(m2[0], base + m2.index);
    last = m2.index + m2[0].length;
  }
  return out + span(text.slice(last), base + last);
}
function list(L, i, ind) {
  const re = /^(\s*)([-*+]|\d+[.)])\s+(.*)$/, tag = /^\s*\d/.test(L[i].t) ? "ol" : "ul", items = [];
  for (let m2; i < L.length && (m2 = re.exec(L[i].t)) && m2[1].length >= ind; ) {
    if (m2[1].length > ind) {
      const [h, j] = list(L, i, m2[1].length);
      items[items.length - 1] += h;
      i = j;
      continue;
    }
    items.push(inline(m2[3], L[i].s + L[i].t.length - m2[3].length));
    i++;
  }
  return [`<${tag}>${items.map((x) => `<li>${x}</li>`).join("")}</${tag}>`, i];
}
function render(md, onBlock, base = 0) {
  const lines = [];
  let pos = 0;
  for (const t of md.split("\n")) {
    lines.push({ t, s: pos + base });
    pos += t.length + 1;
  }
  const html = [];
  let i = 0;
  const L = (n) => lines[n];
  const special = (t) => /^(```|-{3,}\s*$|#{1,6}\s|\s*([-*+]|\d+[.)])\s|\s*\|)/.test(t);
  while (i < lines.length) {
    const { t, s } = L(i);
    let m2;
    if (!t.trim()) {
      i++;
      continue;
    }
    if (/^-{3,}\s*$/.test(t)) {
      html.push("<hr>");
      i++;
    } else if (t.startsWith("```")) {
      const body = [];
      i++;
      while (i < lines.length && !L(i).t.startsWith("```")) {
        body.push(span(L(i).t, L(i).s));
        i++;
      }
      i++;
      html.push(`<pre><code>${body.join("\n")}</code></pre>`);
    } else if (m2 = /^(#{1,6})\s+(.*)$/.exec(t)) {
      html.push(`<h${m2[1].length}>${inline(m2[2], s + t.length - m2[2].length)}</h${m2[1].length}>`);
      i++;
    } else if (/^\s*([-*+]|\d+[.)])\s/.test(t)) {
      const [h, j] = list(lines, i, /^\s*/.exec(t)[0].length);
      html.push(h);
      i = j;
    } else if (/^\s*\|/.test(t) && i + 1 < lines.length && /^[\s|:-]+$/.test(L(i + 1).t) && L(i + 1).t.includes("-")) {
      const row = (ln, tag) => "<tr>" + [...ln.t.matchAll(/[^|]+/g)].map((c) => {
        const lead = c[0].length - c[0].trimStart().length;
        return `<${tag}>${inline(c[0].trim(), ln.s + c.index + lead)}</${tag}>`;
      }).join("") + "</tr>";
      const rows = [row(L(i), "th")];
      i += 2;
      while (i < lines.length && /^\s*\|/.test(L(i).t)) rows.push(row(L(i++), "td"));
      html.push(`<table>${rows.join("")}</table>`);
    } else {
      const ps = [];
      while (i < lines.length && L(i).t.trim() && (!ps.length || !special(L(i).t))) {
        ps.push(inline(L(i).t, L(i).s));
        i++;
      }
      html.push(`<p>${ps.join("\n")}</p>`);
    }
    if (onBlock) {
      const last = lines[Math.min(i, lines.length) - 1];
      onBlock(s, last.s + last.t.length, html.at(-1));
    }
  }
  return html.join("\n");
}

// src/core/track.js
var anchorContext = (md, a, b) => ({ quote: md.slice(a, b), before: md.slice(Math.max(0, a - 40), a), after: md.slice(b, b + 40) });
var ctx = (md, a, b) => ({ anchor: anchorContext(md, a, b) });
var blank = (md, a, b) => !md.slice(a, b).trim();
function pointFor(prev, next, b) {
  if (prev && prev.b === b) return prev.e;
  if (next && next.b === b) return next.s;
  return prev ? prev.e : next ? next.s : 0;
}
function subtract(a, z, k) {
  if (k.start === k.end) return k.start > a && k.start < z ? [[a, k.start], [k.start, z]] : [[a, z]];
  if (k.start >= z || k.end <= a) return [[a, z]];
  return [[a, k.start], [k.end, z]].filter(([x, y]) => y > x && x >= a && y <= z);
}
function extract(md, segs, comments = []) {
  const edits = [];
  for (let i = 0, j; i < segs.length; i = j) {
    for (j = i; j < segs.length && segs[j].kind !== "orig"; j++) ;
    if (j === i) {
      j++;
      continue;
    }
    const dels = [];
    let text = "", b;
    for (const g of segs.slice(i, j)) {
      if (g.kind === "ins") {
        text += g.text;
        b ??= g.b;
        continue;
      }
      const l = dels[dels.length - 1];
      if (l && g.s >= l.e && blank(md, l.e, g.s)) l.e = g.e;
      else dels.push({ s: g.s, e: g.e });
    }
    dels.forEach((d, k) => edits.push(k === 0 && text ? { op: "replace", start: d.s, end: d.e, text } : { op: "delete", start: d.s, end: d.e }));
    if (!dels.length && text) {
      const p = pointFor(segs[i - 1], segs[j], b);
      edits.push({ op: "insert", start: p, end: p, text });
    }
  }
  const blockers = [...edits], out = [...edits], notes = [];
  for (const c of comments) {
    const text = (c.text ?? "").trim();
    if (!text) continue;
    const own = edits.find((k) => k.op === "delete" && k.start <= c.start && c.end <= k.end);
    if (own) {
      own.text = own.text ? `${own.text}; ${text}` : text;
      if (c.reopened) own.reopened = true;
      continue;
    }
    let pieces = [[c.start, c.end]];
    for (const k of blockers) pieces = pieces.flatMap(([a, z]) => subtract(a, z, k));
    pieces.sort((x, y) => y[1] - y[0] - (x[1] - x[0]));
    if (!pieces.length || pieces[0][1] <= pieces[0][0]) {
      notes.push(`Comment on "${md.slice(c.start, c.end).replace(/\n/g, " ")}": ${text}`);
      continue;
    }
    const [start2, end] = pieces[0];
    const r = { op: "comment", start: start2, end, text };
    if (c.reopened) r.reopened = true;
    blockers.push(r);
    out.push(r);
  }
  return { redlines: out.map((r) => ({ ...r, anchor: anchorContext(md, r.start, r.end) })), note: notes.join("\n") };
}
function buildReview(md, segs, comments = [], overallNote = "") {
  const positioned = comments.filter((c) => Number.isSafeInteger(c.start) && Number.isSafeInteger(c.end));
  const { redlines, note } = extract(md, segs, positioned);
  for (const c of comments) if (c.reopened && !Number.isSafeInteger(c.start))
    redlines.push({ op: "comment", anchor: anchorOf(c), reopened: true, text: c.text });
  const historyNotes = comments.filter((c) => !c.reopened && c.text?.trim() && Number.isSafeInteger(c.start) && Number.isSafeInteger(c.end)).map((c) => ({ ...ctx(md, c.start, c.end), text: c.text.trim() }));
  return { redlines, note: [overallNote.trim(), note].filter(Boolean).join("\n"), historyNotes };
}

// src/core/draft.js
function responseFromText(item, index) {
  const number = index + 1;
  return typeof item === "string" ? { id: number, number, text: item } : { id: item.id, number, text: item.text };
}
function buildDraft(items) {
  if (!Array.isArray(items)) throw new Error("Draft needs at least one Response");
  return selectDraft(items.map(responseFromText));
}
function selectDraft(sources, ids, mode = "concat") {
  const responses = ids ? sources.filter(({ id }) => ids.includes(id)) : sources;
  if (!responses.length) throw new Error("Draft needs at least one Response");
  const canvas = mode === "carry" ? [responses.at(-1)] : responses;
  const marked = canvas.length > 1;
  let markdown = "";
  const sections = canvas.map(({ id, text, number }, i) => {
    const markerStart = markdown.length;
    if (marked) markdown += `---

###### Response ${number}

`;
    const start2 = markdown.length;
    markdown += text;
    if (i < canvas.length - 1) markdown += "\n\n";
    return { id, start: start2, end: start2 + text.length, markerStart, marked };
  });
  return { markdown, sections };
}
function omitRange(items, index, startKey) {
  const item = items[index];
  return index + 1 < items.length ? { start: item[startKey], end: items[index + 1][startKey] } : { start: items[index - 1].end, end: item.end };
}
function draftOmissions({ markdown, sections }, strikes) {
  const omitted = [], visible = [];
  sections.forEach((section, i) => {
    const blocks = [];
    render(markdown.slice(section.start, section.end), (start2, end, html) => {
      const spans = [...html.matchAll(/data-s="(\d+)" data-e="(\d+)"/g)].map(([, a, b]) => [section.start + Number(a), section.start + Number(b)]);
      const struck = spans.length > 0 && spans.every(([a, b]) => strikes.some((r) => r.start <= a && r.end >= b));
      blocks.push({ start: section.start + start2, end: section.start + end, spans, struck });
    });
    if (blocks.length && blocks.every((block) => block.struck)) {
      omitted.push(omitRange(sections, i, "markerStart"));
      return;
    }
    blocks.forEach((block, j) => {
      if (block.struck) omitted.push(omitRange(blocks, j, "start"));
      else visible.push(...block.spans);
    });
  });
  const merged = [];
  for (const range of omitted) {
    const last = merged.at(-1);
    if (last && range.start <= last.end) last.end = Math.max(last.end, range.end);
    else merged.push(range);
  }
  return { omitted: merged, visible };
}
function serializeDraft(draft, redlines = [], note = "") {
  const { markdown, sections } = draft;
  if (sections.length === 1 || !redlines.some((r) => r.op === "delete")) return serialize(markdown, redlines, note);
  const anchored = redlines.map((r) => {
    const pos = resolveAnchor(markdown, r);
    return pos ? { ...r, ...pos } : { ...r, unresolved: true };
  });
  const { omitted, visible } = draftOmissions(draft, anchored.filter((r) => !r.unresolved && r.op === "delete"));
  if (!omitted.length) return serialize(markdown, redlines, note);
  const kept = anchored.flatMap((r) => {
    if (r.unresolved || !omitted.some(({ start: start2, end }) => r.start < end && (r.end > start2 || r.start === r.end && r.start === start2))) return [r];
    if (r.op !== "delete") return [];
    return visible.flatMap(([a, b]) => {
      const start2 = Math.max(r.start, a), end = Math.min(r.end, b);
      return start2 < end ? [{ ...r, start: start2, end, anchor: anchorContext(markdown, start2, end) }] : [];
    });
  });
  return serialize(markdown, kept, note, omitted);
}

// src/transcript.js
function transcriptDir(cwd, home2 = homedir2()) {
  return join2(home2, ".claude", "projects", cwd.replace(/[/.]/g, "-"));
}
var normalizeCwd = (cwd) => {
  try {
    return realpathSync(cwd);
  } catch {
    return resolve(cwd);
  }
};
var textOf = (content) => typeof content === "string" ? content : Array.isArray(content) ? content.filter((b) => b && typeof b === "object" && (b.type === "text" || b.type === "output_text")).map((b) => b.text).join("\n") : "";
var assistantTexts = (jsonl) => jsonl.split("\n").flatMap((line) => {
  let entry;
  try {
    entry = JSON.parse(line);
  } catch {
    return [];
  }
  if (!entry || typeof entry !== "object") return [];
  const text = entry.type === "assistant" && !entry.isSidechain ? textOf(entry.message?.content) : "";
  return text.trim() ? [text] : [];
});
var sessionResponses = (texts, sessionId) => texts.map((text, index) => responseFromText({ id: `${sessionId}:${index}`, text }, index));
function claudeResponses(jsonl, sessionId = "session") {
  return sessionResponses(assistantTexts(jsonl), sessionId);
}
function parseCodex(jsonl, cwd, sessionId = "session") {
  cwd = normalizeCwd(cwd);
  const lines = jsonl.split("\n");
  let matchesCwd = false, subagent = false, id = sessionId;
  const entries = [];
  for (let index = 0; index < lines.length; index++) {
    let entry;
    try {
      entry = JSON.parse(lines[index]);
    } catch {
      continue;
    }
    if (!entry || typeof entry !== "object") continue;
    if (entry.type === "session_meta") {
      const meta = entry.payload && typeof entry.payload === "object" ? entry.payload : entry;
      matchesCwd = typeof meta.cwd === "string" && normalizeCwd(meta.cwd) === cwd;
      id = meta.id ?? sessionId;
      subagent = Boolean(meta.parent_session_id || meta.subagent || meta.agent_id || meta.source?.subagent || meta.source === "subagent");
    }
    if (entry.type === "response_item") {
      const item = entry.payload && typeof entry.payload === "object" ? entry.payload : entry;
      if (item.type !== "message" || item.role !== "assistant") continue;
      const text = textOf(item.content);
      if (text.trim()) entries.push(text);
    }
  }
  return { id, responses: matchesCwd && !subagent ? sessionResponses(entries, id) : [] };
}
function filesUnder(dir) {
  try {
    return readdirSync(dir, { withFileTypes: true }).flatMap((entry) => {
      const path = join2(dir, entry.name);
      return entry.isDirectory() ? filesUnder(path) : entry.isFile() && entry.name.endsWith(".jsonl") ? [path] : [];
    });
  } catch {
    return [];
  }
}
var hosts = {
  claude: {
    files(cwd, home2) {
      const dir = transcriptDir(cwd, home2);
      try {
        return readdirSync(dir).filter((name) => name.endsWith(".jsonl")).map((name) => join2(dir, name));
      } catch {
        return [];
      }
    },
    read(jsonl, cwd, fileId) {
      return { id: fileId, responses: claudeResponses(jsonl, fileId) };
    }
  },
  codex: {
    files(_cwd, home2) {
      return filesUnder(join2(home2, ".codex", "sessions")).filter((file) => basename(file).startsWith("rollout-"));
    },
    read: parseCodex
  }
};
function readSession(file, host, cwd) {
  let jsonl;
  try {
    jsonl = readFileSync2(file, "utf8");
  } catch {
    return null;
  }
  const { id, responses } = hosts[host].read(jsonl, cwd, basename(file, ".jsonl"));
  return responses.length ? { id, responses } : null;
}
function readResponseSession(host, cwd = process.cwd(), home2 = homedir2()) {
  const names = Object.keys(hosts);
  const load = (names2) => {
    const candidates = [];
    for (const name of names2) for (const file of hosts[name].files(cwd, home2)) {
      try {
        candidates.push({ name, file, mtime: statSync(file).mtimeMs });
      } catch {
      }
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

// src/history.js
import { createHash } from "node:crypto";
import { mkdirSync as mkdirSync2, readFileSync as readFileSync3, writeFileSync as writeFileSync2 } from "node:fs";
import { homedir as homedir3 } from "node:os";
import { join as join3 } from "node:path";
var historyFile = (key, home2 = homedir3()) => join3(home2 ?? homedir3(), ".redline", "history", createHash("sha1").update(String(key)).digest("hex") + ".json");
function loadHistory(key, home2) {
  try {
    const j = JSON.parse(readFileSync3(historyFile(key, home2), "utf8"));
    return Array.isArray(j.items) ? j.items.map((item) => {
      const { quote, before, after, ...rest } = item;
      return { ...rest, anchor: anchorOf(item) };
    }) : [];
  } catch {
    return [];
  }
}
function saveHistory(key, items, home2) {
  const f = historyFile(key, home2);
  mkdirSync2(join3(f, ".."), { recursive: true });
  writeFileSync2(f, JSON.stringify({ key, items }, null, 1));
}
function mergeHistory(prev, notes = [], threads = []) {
  const round = prev.reduce((m2, h) => Math.max(m2, h.round), 0) + 1;
  const items = prev.map((h) => {
    const { quote, before, after, ...rest } = h;
    return { ...rest, anchor: anchorOf(h), replies: [...h.replies ?? []] };
  });
  for (const { id, reply } of threads) {
    const h = items.find((x) => x.id === id);
    if (h && reply?.trim()) h.replies.push(reply.trim());
  }
  notes.forEach((n, i) => items.push({
    id: `r${round}-${i + 1}`,
    anchor: anchorOf(n),
    text: n.text.trim(),
    round,
    replies: []
  }));
  return items;
}

// src/review-server.js
var CORE_MODULES = /* @__PURE__ */ new Set(["render.js", "surface.js", "serialize.js", "anchor.js", "track.js", "draft.js"]);
var reviewPage = asset("review.html");
function sourceFor(file, agentHost, home2) {
  const session = file ? null : readResponseSession(agentHost, process.cwd(), home2);
  const responses = session?.responses ?? [];
  return {
    responses,
    markdown: file ? readFileSync4(file, "utf8") : responses.at(-1)?.text,
    key: file ? resolve2(file) : session?.id
  };
}
function submissionFor(draft, input, history, responses, responseIds) {
  const { segments, comments, overallNote, threads = [] } = input;
  if (!Array.isArray(segments) || !Array.isArray(comments) || typeof overallNote !== "string") throw new Error("invalid tracked edits");
  if (!Array.isArray(threads) || threads.some((thread) => !thread || typeof thread.id !== "string" || typeof thread.reply !== "string") || new Set(threads.map((thread) => thread.id)).size !== threads.length) throw new Error("invalid threads");
  for (const segment of segments) {
    if (!segment || !["orig", "del", "ins"].includes(segment.kind) || !Number.isSafeInteger(segment.b) || segment.b < 0 || typeof segment.text !== "string") throw new Error("invalid tracked segment");
    if (segment.kind === "ins") continue;
    if (!Number.isSafeInteger(segment.s) || !Number.isSafeInteger(segment.e) || segment.s < 0 || segment.e < segment.s || segment.e > draft.markdown.length || draft.markdown.slice(segment.s, segment.e) !== segment.text) throw new Error("tracked segment does not match the selected Draft");
  }
  const reopenedIds = /* @__PURE__ */ new Set();
  const normalized = comments.map((comment) => {
    if (!comment || typeof comment.text !== "string") throw new Error("invalid comment");
    if (comment.reopened) {
      if (typeof comment.threadId !== "string" || !threads.some((thread2) => thread2.id === comment.threadId) || reopenedIds.has(comment.threadId)) throw new Error("invalid reopened comment");
      reopenedIds.add(comment.threadId);
      const item = history.find((entry) => entry.id === comment.threadId);
      const thread = threads.find((entry) => entry.id === comment.threadId);
      if (!item) throw new Error("invalid reopened comment");
      const position = resolveAnchor(draft.markdown, { op: "comment", anchor: item.anchor });
      return { ...position, anchor: item.anchor, reopened: true, text: reopenedText(item, thread.reply) };
    }
    if (!Number.isSafeInteger(comment.start) || !Number.isSafeInteger(comment.end) || comment.start < 0 || comment.end < comment.start || comment.end > draft.markdown.length) throw new Error("invalid comment");
    return { start: comment.start, end: comment.end, text: comment.text };
  });
  if (reopenedIds.size !== threads.length || threads.some((thread) => !reopenedIds.has(thread.id))) throw new Error("invalid threads");
  const built = buildReview(draft.markdown, segments, normalized, overallNote);
  const carries = input.redlines?.filter((redline) => redline?.op === "carry") ?? [];
  for (const carry of carries) {
    const quote = carry.source?.anchor?.quote;
    const targetAnchor = carry.anchor;
    const source = responses[carry.source?.response - 1];
    const sourceAnchor = carry.source?.anchor;
    const sourceStart = sourceAnchor?.start, sourceEnd = sourceAnchor?.end;
    const targetQuote = targetAnchor?.quote ?? "";
    const canvas = responseIds && responses.filter(({ id }) => responseIds.includes(id)).at(-1);
    const validMode = input.mode === "carry" && responseIds;
    const validTarget = Number.isSafeInteger(carry.start) && Number.isSafeInteger(carry.end) && carry.start >= 0 && carry.end >= carry.start && carry.end <= draft.markdown.length && targetAnchor && typeof targetQuote === "string" && targetQuote === draft.markdown.slice(carry.start, carry.end);
    const validSource = typeof quote === "string" && quote && source && source.number < canvas?.number && responseIds.includes(source.id) && Number.isSafeInteger(sourceStart) && Number.isSafeInteger(sourceEnd) && sourceStart >= 0 && sourceEnd > sourceStart && sourceEnd <= source.text.length && source.text.slice(sourceStart, sourceEnd) === quote;
    if (!validMode || !validTarget || !validSource || carry.text !== void 0 && typeof carry.text !== "string") throw new Error("invalid carry");
  }
  return { redlines: [...built.redlines, ...carries], note: built.note, freshNotes: built.historyNotes, threads };
}
function createReviewHandler({ prefix, markdown, responses, key, home: home2, armIdle, recordOutput, closeReview }) {
  let completed = false;
  const send = (req, res, code, type, body) => {
    if (!completed && req.method === "GET" && code === 200) armIdle();
    res.writeHead(code, { "content-type": type });
    res.end(body);
  };
  const acknowledge = (res, output) => {
    recordOutput(output);
    completed = true;
    res.once("close", () => closeReview(output));
    res.writeHead(200, { "content-type": "text/plain" });
    res.end("ok");
  };
  return (req, res) => {
    const requestPath = (req.url ?? "").split("?", 1)[0];
    const path = requestPath.startsWith(prefix + "/") ? requestPath.slice(prefix.length) : null;
    if (req.method === "GET" && path === "/") return send(req, res, 200, "text/html", reviewPage);
    if (req.method === "GET" && path === "/doc") return send(req, res, 200, "text/plain; charset=utf-8", markdown);
    if (req.method === "GET" && path === "/responses") return send(req, res, 200, "application/json", JSON.stringify(responses));
    if (req.method === "GET" && path === "/history") return send(req, res, 200, "application/json", JSON.stringify(loadHistory(key, home2)));
    const moduleName = path?.startsWith("/core/") && path.slice("/core/".length);
    if (req.method === "GET" && CORE_MODULES.has(moduleName)) {
      try {
        return send(req, res, 200, "text/javascript", asset(`core/${moduleName}`));
      } catch {
        return send(req, res, 404, "text/plain", "not found");
      }
    }
    if (req.method === "POST" && path === "/submit") {
      if (completed) return send(req, res, 409, "text/plain", "review already completed");
      let body = "";
      req.on("data", (chunk) => {
        body += chunk;
      });
      req.on("end", () => {
        if (completed) return res.writeHead(409).end("review already completed");
        try {
          const input = JSON.parse(body);
          const { responseIds } = input;
          let draft;
          if (responses.length && responseIds !== void 0) {
            if (!Array.isArray(responseIds) || !responseIds.length || new Set(responseIds).size !== responseIds.length || responseIds.some((id) => !responses.some((response) => response.id === id))) throw new Error("invalid responseIds");
            draft = selectDraft(responses, responseIds, input.mode === "carry" ? "carry" : "concat");
          } else draft = buildDraft([{ id: key, text: markdown }]);
          const previous = loadHistory(key, home2);
          const { redlines, note, freshNotes, threads } = submissionFor(draft, input, previous, responses, responseIds);
          const payload = serializeDraft(draft, redlines, note);
          saveHistory(key, mergeHistory(previous, freshNotes, threads), home2);
          acknowledge(res, payload);
        } catch (error) {
          send(req, res, 400, "text/plain", String(error.message));
        }
      });
      return;
    }
    if (req.method === "POST" && path === "/cancel") {
      if (completed) return send(req, res, 409, "text/plain", "review already completed");
      return acknowledge(res, "CANCELLED");
    }
    send(req, res, 404, "text/plain", "not found");
  };
}
function serveReview({ reviewId, file, agentHost, home: home2, fail }) {
  const files = reviewId && reviewFiles(reviewId, home2);
  let source;
  try {
    source = sourceFor(file, agentHost, home2);
  } catch {
    fail(`redline: cannot read ${file}`, 2);
  }
  const { responses, markdown, key } = source;
  if (markdown == null) fail("redline: no assistant Response found; usage: redline [file.md]", 2);
  const bindAddress = bindAddressFromEnv(process.env);
  const advertised = advertisedHost(bindAddress);
  if (bindAddress && !advertised) fail("redline: no usable non-internal interface address found for wildcard bind", 2);
  const prefix = bindAddress ? `/${randomBytes2(16).toString("hex")}` : "";
  const timeoutValue = process.env.REDLINE_TIMEOUT;
  const timeout = Number(timeoutValue ?? 30 * 60 * 1e3);
  const disabledLocalTimeout = !bindAddress && timeoutValue === "0";
  if (timeoutValue !== void 0 && !/^\d+$/.test(timeoutValue) || !Number.isSafeInteger(timeout) || timeout < 0 || timeout > 2147483647 || timeout === 0 && !disabledLocalTimeout)
    fail("redline: REDLINE_TIMEOUT must be an integer from 1 to 2147483647 milliseconds", 2);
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
    if (!reviewId) process.stdout.write(`${output}
`);
  };
  server = createServer(createReviewHandler({ prefix, markdown, responses, key, home: home2, armIdle, recordOutput, closeReview }));
  server.on("error", (error) => fail(`redline: ${error.message}`, 1));
  const onListening = () => {
    const address = advertised.includes(":") && !advertised.startsWith("[") ? `[${advertised}]` : advertised;
    const hostname = /[^\x00-\x7f]/.test(address) ? domainToASCII(address) || address : address;
    url = `http://${hostname}:${server.address().port}${prefix}/`;
    console.error(`redline listening on ${url}`);
    if (files) writeReviewState(files.ready, { url, pid: process.pid });
    if (!reviewId) printQr(url, bindAddress);
    if (!bindAddress && process.env.REDLINE_NO_OPEN !== "1") spawn("open", [url], { detached: true, stdio: "ignore" }).on("error", () => {
    }).unref();
    armIdle();
  };
  if (bindAddress === "::") server.listen({ host: bindAddress, port: 0, ipv6Only: false }, onListening);
  else server.listen(0, bindAddress || "127.0.0.1", onListening);
}

// bin/redline.js
var cliPath = fileURLToPath(import.meta.url);
var args = process.argv.slice(2);
var home = process.env.REDLINE_HOME || void 0;
var validId = (id) => /^[0-9a-f]{8}-[0-9a-f]{4}-4[0-9a-f]{3}-[89ab][0-9a-f]{3}-[0-9a-f]{12}$/i.test(id ?? "");
var exitWithError = (message, code) => {
  console.error(message);
  process.exit(code);
};
var failReview = (id) => (message, code) => {
  completeReview(reviewFiles(id, home), { error: message, code });
  exitWithError(message, code);
};
function checkStoredError(record, discardFile) {
  if (!record.error) return;
  if (discardFile) rmSync2(discardFile, { force: true });
  exitWithError(record.error, record.code ?? 1);
}
function parseOptions(values) {
  let file = null, agentHost = null;
  for (let i = 0; i < values.length; i++) {
    if (values[i] === "--host") {
      if (!values[i + 1] || values[i + 1].startsWith("--")) return { file, agentHost, error: "--host requires a value" };
      agentHost = values[++i];
    } else if (!values[i].startsWith("--")) file ??= values[i];
  }
  return { file, agentHost };
}
function checkFile(file, fail = exitWithError) {
  if (!file) return;
  try {
    accessSync(file, constants.R_OK);
    if (!statSync2(file).isFile()) throw new Error("not a file");
  } catch {
    fail(`redline: cannot read ${file}`, 2);
  }
}
async function wait(id, timeout) {
  const state = await waitForReview(reviewFiles(id, home), timeout);
  if (state.status === "missing") exitWithError(`redline: review ${id} was not found`, 2);
  if (state.status === "server-exited") exitWithError(`redline: review ${id} server exited before the review was submitted`, 1);
  if (state.status === "timed-out") exitWithError(`redline: review ${id} is still waiting`, 3);
  if (state.status !== "completed") exitWithError("redline: invalid review state", 1);
  checkStoredError(state.result);
  process.stdout.write(`${state.result.output}
`);
  process.exit(0);
}
async function start(file, agentHost) {
  checkFile(file);
  const id = randomUUID();
  const files = reviewFiles(id, home);
  const stateDir = dirname2(files.ready);
  mkdirSync3(stateDir, { recursive: true, mode: 448 });
  chmodSync2(stateDir, 448);
  const child = spawn2(process.execPath, [cliPath, "--serve", id, ...file ? ["--file", resolve3(file)] : [], ...agentHost ? ["--host", agentHost] : []], {
    cwd: process.cwd(),
    env: process.env,
    detached: true,
    stdio: "ignore"
  });
  let spawnError;
  child.once("error", (error) => {
    spawnError = error;
  });
  child.unref();
  const started = Date.now();
  let record;
  while (!(record = readReviewState(files.ready) ?? readReviewState(files.result)) && !spawnError && Date.now() - started < 1e4)
    await new Promise((resolve4) => setTimeout(resolve4, 50));
  if (spawnError) exitWithError(`redline: ${spawnError.message}`, 1);
  if (!record) exitWithError("redline: server failed to start", 1);
  checkStoredError(record, files.result);
  process.stdout.write(`Review id: ${id}
URL: ${record.url}
`);
  printQr(record.url, bindAddressFromEnv(process.env));
  process.exit(0);
}
function serve(id, file, agentHost) {
  const fail = id ? failReview(id) : exitWithError;
  checkFile(file, fail);
  serveReview({ reviewId: id, file, agentHost, home, fail });
}
async function main() {
  if (args[0] === "wait") {
    const id = args[1], timeoutIndex = args.indexOf("--timeout");
    const timeout = timeoutIndex < 0 ? Infinity : Number(args[timeoutIndex + 1]);
    if (!validId(id) || timeoutIndex >= 0 && (!Number.isSafeInteger(timeout) || timeout < 1)) exitWithError("redline: usage: redline wait <id> [--timeout ms]", 2);
    return wait(id, timeout);
  }
  if (args[0] === "start") {
    const { file: file2, agentHost: agentHost2, error: error2 } = parseOptions(args.slice(1));
    if (error2) exitWithError(`redline: ${error2}`, 2);
    return start(file2, agentHost2);
  }
  if (args[0] === "--serve") {
    const id = args[1];
    if (!validId(id)) exitWithError("redline: invalid review id", 2);
    const { file: file2, agentHost: agentHost2, error: error2 } = parseOptions(args.slice(2));
    if (error2) failReview(id)(`redline: ${error2}`, 2);
    return serve(id, file2, agentHost2);
  }
  const { file, agentHost, error } = parseOptions(args);
  if (error) exitWithError(`redline: ${error}`, 2);
  serve(null, file, agentHost);
}
await main();
