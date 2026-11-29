// Byte-mode QR, level L, mask 0. These equal-block versions cover token URLs through the DNS name limit.
const SPECS = [
  [4, 100, 20, 1, 80], [6, 172, 18, 2, 136], [11, 404, 20, 4, 324],
];
const ALIGN = { 4: [6, 26], 6: [6, 34], 11: [6, 30, 54] };

function bits(value, count) {
  return Array.from({ length: count }, (_, i) => (value >>> (count - i - 1)) & 1);
}
function multiply(x, y) {
  let z = 0;
  for (; y; y >>>= 1) {
    if (y & 1) z ^= x;
    x <<= 1;
    if (x & 0x100) x ^= 0x11d;
  }
  return z;
}
function remainder(data, count) {
  let poly = [1];
  for (let i = 0, root = 1; i < count; i++, root = multiply(root, 2)) {
    const next = Array(poly.length + 1).fill(0);
    poly.forEach((v, j) => { next[j] ^= v; next[j + 1] ^= multiply(v, root); });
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
  const spec = SPECS.find(([version, , , , dataCount]) =>
    4 + (version < 10 ? 8 : 16) + bytes.length * 8 <= dataCount * 8);
  if (!spec) return null;
  const [version, total, eccCount, blockCount, dataCount] = spec;
  const payload = [...bits(4, 4), ...bits(bytes.length, version < 10 ? 8 : 16)];
  for (const byte of bytes) payload.push(...bits(byte, 8));
  payload.push(...Array(Math.min(4, dataCount * 8 - payload.length)).fill(0));
  while (payload.length % 8) payload.push(0);
  const data = [];
  for (let i = 0; i < payload.length; i += 8) data.push(payload.slice(i, i + 8).reduce((n, b) => n * 2 + b, 0));
  for (let pad = 0xec; data.length < dataCount; pad ^= 0xec ^ 0x11) data.push(pad);

  const dataPerBlock = dataCount / blockCount;
  const blocks = Array.from({ length: blockCount }, (_, i) => data.slice(i * dataPerBlock, (i + 1) * dataPerBlock));
  const ecc = blocks.map(block => remainder(block, eccCount));
  const codewords = [];
  for (let i = 0; i < dataPerBlock; i++) for (const block of blocks) codewords.push(block[i]);
  for (let i = 0; i < eccCount; i++) for (const block of ecc) codewords.push(block[i]);
  if (codewords.length !== total) throw new Error('Invalid QR block table');

  const size = version * 4 + 17;
  const grid = Array.from({ length: size }, () => Array(size).fill(null));
  const set = (x, y, value) => { if (x >= 0 && y >= 0 && x < size && y < size) grid[y][x] = !!value; };
  const finder = (cx, cy) => {
    for (let dy = -1; dy <= 7; dy++) for (let dx = -1; dx <= 7; dx++) {
      const x = cx + dx, y = cy + dy;
      set(x, y, dx >= 0 && dx <= 6 && dy >= 0 && dy <= 6 &&
        (dx === 0 || dx === 6 || dy === 0 || dy === 6 || (dx >= 2 && dx <= 4 && dy >= 2 && dy <= 4)));
    }
  };
  finder(0, 0); finder(size - 7, 0); finder(0, size - 7);
  for (const y of ALIGN[version]) for (const x of ALIGN[version]) {
    if (grid[y][x] !== null) continue;
    for (let dy = -2; dy <= 2; dy++) for (let dx = -2; dx <= 2; dx++)
      set(x + dx, y + dy, Math.max(Math.abs(dx), Math.abs(dy)) !== 1);
  }
  for (let i = 8; i < size - 8; i++) {
    if (grid[6][i] === null) set(i, 6, i % 2 === 0);
    if (grid[i][6] === null) set(6, i, i % 2 === 0);
  }
  // Both format strips carry the same encoded level L / mask 0 word.
  const f = i => (0x77c4 >>> i) & 1;
  for (let i = 0; i <= 5; i++) set(8, i, f(i));
  set(8, 7, f(6)); set(8, 8, f(7)); set(7, 8, f(8));
  for (let i = 9; i < 15; i++) set(14 - i, 8, f(i));
  for (let i = 0; i < 8; i++) set(size - 1 - i, 8, f(i));
  for (let i = 8; i < 15; i++) set(8, size - 15 + i, f(i));
  set(8, size - 8, true);
  if (version === 11) {
    const info = 0xbbf6; // Version 11 with its BCH check bits.
    for (let i = 0; i < 18; i++) {
      const bit = ((info >>> i) & 1) !== 0;
      const a = size - 11 + i % 3, b = Math.floor(i / 3);
      set(a, b, bit); set(b, a, bit);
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
        let dark = bitIndex < codewords.length * 8 && ((codewords[bitIndex >>> 3] >>> (7 - (bitIndex & 7))) & 1) !== 0;
        bitIndex++;
        if ((x + y) % 2 === 0) dark = !dark;
        grid[y][x] = dark;
      }
    }
    upward = !upward;
  }
  return grid;
}

export function terminalQr(url) {
  const grid = encode(url);
  if (!grid) return 'redline: QR unavailable: URL is too long for this QR encoder';
  const size = grid.length + 8;
  const chars = [' ', '▄', '▀', '█'];
  const cell = (x, y) => x < 0 || y < 0 || x >= grid.length || y >= grid.length ? false : grid[y][x];
  return Array.from({ length: Math.ceil(size / 2) }, (_, row) => {
    const y = row * 2 - 4, out = [];
    for (let col = 0; col < size; col++) {
      const x = col - 4, a = cell(x, y), b = cell(x, y + 1);
      out.push(chars[(a ? 2 : 0) | (b ? 1 : 0)]);
    }
    return `\x1b[30;47m${out.join('')}\x1b[0m`;
  }).join('\n');
}

export function printQr(url, bindAddress, stream = process.stderr) {
  if (bindAddress) stream.write(`${terminalQr(url)}\n`);
}
