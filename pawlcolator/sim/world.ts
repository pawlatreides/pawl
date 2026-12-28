/** The pool program itself (../program/build/pool.so) on a local chain with toly's real programs, and somebody to call it. */
import { Keypair, PublicKey, SystemProgram, TransactionInstruction, type AccountMeta } from "@solana/web3.js";
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";
import { Exchange, P, PAWL, TERMS, USDC, core, money, rec, usd, type Sent } from "./chain.js";
import { TOKEN_PROGRAM } from "./vendor/percolator-next/wire.js";

const so = process.env.POOL_SO ?? new URL("../program/build/pool.so", import.meta.url).pathname;
/** `POOL_ID`: the address of a deployed copy, for live.ts. */
export const ID = process.env.POOL_ID ? new PublicKey(process.env.POOL_ID) : new PublicKey(createHash("sha256").update("pool program, local tests").digest());
export const CLOCK = new PublicKey("SysvarC1ock11111111111111111111111111111111");
/** `TRIAL=1`: the small copy for our own money. Its settings are in ../program/trial.sh. */
export const TRIAL = !!process.env.TRIAL;
export const TARGET = usd(TRIAL ? 100 : 2_500), RECEIPT = 152;
export let passed = 0, failed = 0;
export const ok = (name: string, good: boolean, more = "") => { good ? passed++ : failed++; console.log(`${good ? "ok  " : "FAIL"} ${name}${more && `  ${more}`}`); };
/** It must be refused, with exactly this code: a wrong reason counts as a failure. */
export const no = (name: string, r: Sent, code: number | string) => {
  const got = r.ok ? "" : /error: (\w+)/.exec(r.code)?.[1] ?? r.code;
  ok(name, got === String(code), r.ok ? "WAS ACCEPTED" : got === String(code) ? `(${r.code})` : `code ${got}, expected ${code}\n${r.logs.slice(-4).join("\n")}`);
};

export const w = (k: PublicKey): AccountMeta => ({ pubkey: k, isSigner: false, isWritable: true });
export const r = (k: PublicKey): AccountMeta => ({ pubkey: k, isSigner: false, isWritable: false });
export const s = (m: AccountMeta): AccountMeta => ({ ...m, isSigner: true });
export const u64 = (n: bigint) => { const b = Buffer.alloc(8); b.writeBigUInt64LE(n); return b; };
export const ix = (op: number, keys: AccountMeta[], ...data: Buffer[]) => new TransactionInstruction({ programId: ID, keys, data: Buffer.concat([Buffer.from([op]), ...data]) });

export class World {
  x: Exchange; pool: PublicKey; portfolio = Keypair.generate(); quote = Keypair.generate(); moneyAt: PublicKey;
  constructor(terms = TERMS) {
    this.x = new Exchange(60, usd(TRIAL ? 50 : 500), PublicKey.default, terms, TRIAL ? 100 : 2_500);
    this.x.c.svm.addProgramFromFile(ID.toBase58() as any, so);
    this.pool = PublicKey.findProgramAddressSync([Buffer.from("pwlp"), this.x.market.publicKey.toBuffer()], ID)[0];
    this.moneyAt = this.x.c.tokens(USDC, this.pool, 0n);
  }
  get c() { return this.x.c; }
  setUp(change: Record<string, PublicKey> = {}, steps = [0, 1, 2]) {
    const { x, c } = this, me = c.payer.publicKey;
    const k = { pool: this.pool, mkt: x.market.publicKey, dex: x.d.dex, money: this.moneyAt, adapter: x.oracle.publicKey, mint: USDC, core: P.core, propamm: P.propamm, dex4: x.d.dex, mkt4: x.market.publicKey, auction: x.k.config, insurance: x.pools.insurance.pool, buffer: x.pools.buffer.pool, mkt5: x.market.publicKey, ...change };
    return c.send([c.empty(this.portfolio.publicKey, rec.PORTFOLIO_SIZE, P.core), c.empty(this.quote.publicKey, rec.PROP_AMM_SIZE, P.propamm),
      ...[ix(0, [w(k.pool), s(w(me)), r(k.mkt), r(k.dex), r(k.money), r(k.mint), r(k.core), r(SystemProgram.programId)]),
      ix(4, [w(k.pool), r(k.dex4), s(w(this.portfolio.publicKey)), r(k.core), r(k.mkt4), r(k.auction), r(k.insurance), r(k.buffer)]),
      ix(5, [w(k.pool), r(k.mkt5), s(w(this.quote.publicKey)), r(k.adapter), r(k.propamm)])].filter((_, i) => steps.includes(i))],
      [this.portfolio, this.quote]);
  }
  person(usdc: bigint) {
    const key = Keypair.generate(), receipt = Keypair.generate();
    return { key, receipt, tokens: this.c.tokens(USDC, key.publicKey, usdc), fresh: true };
  }
  deposit(p: Person, n: bigint, change: Record<string, PublicKey> = {}, signs = true) {
    const k = { pool: this.pool, receipt: p.receipt.publicKey, owner: p.key.publicKey, money: this.moneyAt, mint: USDC, token: TOKEN_PROGRAM, ...change };
    const receipt = w(k.receipt), first = p.fresh && signs;
    const out = this.c.send([...(p.fresh ? [this.c.empty(p.receipt.publicKey, RECEIPT, ID)] : []),
      ix(1, [w(k.pool), first ? s(receipt) : receipt, s(r(k.owner)), w(p.tokens), r(k.mint), w(k.money), r(k.token)], u64(n))], p.fresh ? [p.key, p.receipt] : [p.key]);
    if (out.ok) p.fresh = false;
    return out;
  }
  refund(p: Person, n: bigint, change: Record<string, PublicKey> = {}, signer: Keypair | null = p.key) {
    const k = { pool: this.pool, receipt: p.receipt.publicKey, owner: p.key.publicKey, dest: p.tokens, money: this.moneyAt, mint: USDC, ...change };
    return this.c.send([ix(2, [w(k.pool), w(k.receipt), signer ? s(r(k.owner)) : r(k.owner), w(k.dest), r(k.mint), w(k.money), r(TOKEN_PROGRAM)], u64(n))], signer ? [signer] : []);
  }
  open(change: Record<string, PublicKey> = {}) {
    const k = { dex: this.x.d.dex, portfolio: this.portfolio.publicKey, money: this.moneyAt, quote: this.quote.publicKey, token: TOKEN_PROGRAM, core: P.core, mkt: this.x.market.publicKey, ...change };
    return this.c.send([ix(3, [w(this.pool), r(k.dex), w(k.portfolio), w(k.money), r(USDC), w(this.x.d.vault), r(k.quote), r(k.token), r(k.core), r(k.mkt)])]);
  }
  /** A deposit after opening. */
  join(p: Person, n: bigint, atLeast = 1n, change: Record<string, PublicKey> = {}) {
    const at = Keypair.generate(), k = { money: this.moneyAt, mint: USDC, ...change };
    const out = this.c.send([this.c.empty(at.publicKey, RECEIPT, ID),
      ix(6, [r(this.pool), s(w(at.publicKey)), s(r(p.key.publicKey)), w(p.tokens), r(k.mint), w(k.money), r(TOKEN_PROGRAM)], u64(n), u64(atLeast))], [p.key, at]);
    return { ...p, receipt: at, fresh: false, out };
  }
  settle(j: PublicKey, change: Record<string, PublicKey> = {}, refresh = true) {
    const x = this.x, k = { portfolio: this.portfolio.publicKey, mkt: x.market.publicKey, adapter: x.oracle.publicKey, money: this.moneyAt, clock: CLOCK, ...change };
    return this.c.send([...(refresh ? [x.refresh(this.portfolio.publicKey)] : []),
      ix(7, [w(this.pool), w(j), w(k.portfolio), r(k.mkt), r(k.adapter), r(x.d.dex), w(k.money), r(USDC), w(x.d.vault), r(TOKEN_PROGRAM), r(P.core), r(k.clock)])]);
  }
  takeBack(p: Person, change: Record<string, PublicKey> = {}, signer: Keypair | null = p.key) {
    const k = { money: this.moneyAt, mint: USDC, owner: p.key.publicKey, ...change };
    return this.c.send([ix(8, [r(this.pool), w(p.receipt.publicKey), signer ? s(r(k.owner)) : r(k.owner), w(p.tokens), r(k.mint), w(k.money), r(TOKEN_PROGRAM)])], signer ? [signer] : []);
  }
  ask(p: Person, n: bigint, signer: Keypair | null = p.key) {
    const o = signer?.publicKey ?? p.key.publicKey;
    return this.c.send([ix(9, [r(this.pool), w(p.receipt.publicKey), signer ? s(r(o)) : r(o)], u64(n))], signer ? [signer] : []);
  }
  exit(p: Person, n: bigint, least = 1n, change: Record<string, PublicKey> = {}, refresh = true, signer: Keypair | null = p.key) {
    const x = this.x, k = { portfolio: this.portfolio.publicKey, mkt: x.market.publicKey, adapter: x.oracle.publicKey, dest: p.tokens, owner: p.key.publicKey, clock: CLOCK, ...change };
    return this.c.send([...(refresh ? [x.refresh(this.portfolio.publicKey)] : []),
      ix(10, [w(this.pool), w(p.receipt.publicKey), signer ? s(r(k.owner)) : r(k.owner), w(k.portfolio), r(k.mkt), r(k.adapter), r(x.d.dex), w(k.dest), r(USDC), w(x.d.vault), r(TOKEN_PROGRAM), r(P.core), r(k.clock)], u64(n), u64(least))], signer ? [signer] : []);
  }
  /** What the pool's portfolio holds now: money, and with unpaid gains. */
  worth() { const p = this.x.pf(this.portfolio.publicKey), cash = p.capital + p.totalLockedMm; return { cash, value: cash + p.legs.reduce((t, l) => t + l.posPnl, 0n) }; }
  /** Another account with the same content, except for some bytes. Only possible on a local chain. */
  forged(of: PublicKey, owner: PublicKey, at: number, bytes: Buffer): PublicKey {
    const k = Keypair.generate().publicKey, d = Buffer.from(this.c.account(of)!); bytes.copy(d, at); this.c.put(k, d, owner); return k;
  }
  /** Runs `f` while some bytes of an account are other bytes. */
  bent(k: PublicKey, owner: PublicKey, at: number, bytes: Buffer, f: () => Sent): Sent {
    const was = Buffer.from(this.c.account(k)!), d = Buffer.from(was); bytes.copy(d, at); this.c.put(k, d, owner);
    const out = f(); this.c.put(k, was, owner); return out;
  }
  read() { const d = this.c.account(this.pool)!; return { isOpen: d[5], live: d.readBigUInt64LE(8) }; }
  shares = (p: Person) => this.c.account(p.receipt.publicKey)!.readBigUInt64LE(72);
}
export type Person = ReturnType<World["person"]>;
export const must = (name: string, a: Sent) => ok(name, a.ok, a.ok ? `${a.cu} CU` : `refused with ${a.code}\n${a.logs.slice(-8).join("\n")}`);

export const done = () => { console.log(`\n${passed} passed, ${failed} failed`); process.exit(failed ? 1 : 0); };
