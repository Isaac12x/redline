import { networkInterfaces } from 'node:os';

export const bindAddressFromEnv = (env = process.env) => (env.REDLINE_BIND_ADDRESS ?? env.REDLINE_HOST)?.replace(/^\[(.*)\]$/, '$1');

export function advertisedHost(bindAddress, interfaces = networkInterfaces()) {
  if (bindAddress !== '0.0.0.0' && bindAddress !== '::') return bindAddress || '127.0.0.1';
  const addresses = Object.values(interfaces).flat().filter((item) => item && !item.internal);
  const ipv4 = addresses.find(({ address, family }) => family === 'IPv4' && !address.startsWith('169.254.'));
  const ipv6 = addresses.find(({ address, family }) => family === 'IPv6' && !/^fe[89ab][0-9a-f]:/i.test(address) && !address.includes('%'));
  if (bindAddress === '0.0.0.0') return ipv4?.address ?? null;
  return ipv4?.address ?? ipv6?.address ?? null;
}
