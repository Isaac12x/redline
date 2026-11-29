import { existsSync, mkdirSync, readFileSync, renameSync, rmSync, writeFileSync, chmodSync } from 'node:fs';
import { randomBytes } from 'node:crypto';
import { homedir } from 'node:os';
import { dirname, join } from 'node:path';
import { connect } from 'node:net';

export function reviewFiles(id, home = homedir()) {
  const base = join(home, '.redline', 'reviews', id);
  return { ready: base + '.ready', result: base + '.result' };
}

export function readReviewState(path) {
  try { return JSON.parse(readFileSync(path, 'utf8')); }
  catch (error) { if (error.code === 'ENOENT') return null; throw error; }
}

export function writeReviewState(path, value) {
  mkdirSync(dirname(path), { recursive: true, mode: 0o700 });
  chmodSync(dirname(path), 0o700);
  const tmp = `${path}.${randomBytes(8).toString('hex')}.tmp`;
  writeFileSync(tmp, JSON.stringify(value), { mode: 0o600 });
  renameSync(tmp, path);
}

export function completeReview(files, result) {
  writeReviewState(files.result, result);
  rmSync(files.ready, { force: true });
}

const reviewServerIsAlive = (pid) => { try { process.kill(pid, 0); return true; } catch (error) { return error.code === 'EPERM'; } };

function legacyServerStopped(url) {
  let target;
  try { target = new URL(url); } catch { return true; }
  return new Promise((resolve) => {
    const socket = connect({ host: target.hostname.replace(/^\[|\]$/g, ''), port: target.port });
    const finish = (stopped) => { socket.destroy(); resolve(stopped); };
    socket.once('connect', () => finish(false));
    socket.once('error', (error) => finish(error.code === 'ECONNREFUSED'));
    socket.setTimeout(250, () => finish(false));
  });
}

export async function waitForReview(files, timeout) {
  const ready = readReviewState(files.ready);
  if (ready?.error) {
    rmSync(files.ready, { force: true });
    return { status: 'completed', result: ready };
  }
  const started = Date.now();
  const legacyStopped = !ready?.pid && ready?.url && !existsSync(files.result) && await legacyServerStopped(ready.url);
  while (true) {
    const result = readReviewState(files.result);
    if (result) {
      if (ready) rmSync(files.ready, { force: true });
      return { status: 'completed', result };
    }
    if (!ready) return { status: 'missing' };
    if (legacyStopped || ready.pid && !reviewServerIsAlive(ready.pid) || !ready.pid && !ready.url) {
      const completed = readReviewState(files.result);
      rmSync(files.ready, { force: true });
      return completed ? { status: 'completed', result: completed } : { status: 'server-exited' };
    }
    const remaining = timeout - (Date.now() - started);
    if (remaining <= 0) return { status: 'timed-out' };
    await new Promise((resolve) => setTimeout(resolve, Math.min(150, remaining)));
  }
}
