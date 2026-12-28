/** A local chain with the real mainnet programs, and one SOL/USDC market on it. No network, no real money. */
import { AccountLayout, createInitializeAccount3Instruction } from "@solana/spl-token";
import { Keypair, PublicKey, SystemProgram, Transaction, type TransactionInstruction } from "@solana/web3.js";
import { getTransactionDecoder } from "@solana/kit";
import { LiteSVM, FailedTransactionMetadata } from "litesvm";
import { readFileSync } from "node:fs";
import * as adapter from "./vendor/percolator-next/adapter.js";
import * as core from "./vendor/percolator-next/core.js";
import * as insurance from "./vendor/percolator-next/insurance.js";
import { initPropAmm, note } from "./vendor/percolator-next/prop-amm.js";
import * as rec from "./vendor/percolator-next/records.js";
import * as reward from "./vendor/percolator-next/reward.js";
import { TOKEN_PROGRAM } from "./vendor/percolator-next/wire.js";

export { adapter, core, rec, reward, insurance };
export const PK = (s: string) => new PublicKey(s);
export const P = {
  core: PK("5wKJyhyfQg7gWXkk6s8pMCCLBAFwzXJgsDNozaDDsGcp"), insurance: PK("Gd4tR9tp52ytHpZBmFUWQtKpRmBeNvzs6hj1tJfAWEMd"),
  reward: PK("9rTjz8B1BMDeppTZprA8NPGUEL5oNWex7D7drwd4XZez"), oracle: PK("9Lcm7g1dEnyxr1d2LMoaKiU98tMZfBLhHwAiYfTERn1D"),
  propamm: PK("4WTUSzX5NFGt2v7vwQhrhBCjHSN8C9vWdXFrNQR5NFmR"),
};
export const USDC = PK("EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v"), PAWL = PK("6AhN5e7UFjUX1CoQoGgYVYzHfQDYaHQJBLxFzZsRYay2");
export const FEED = PK("7UVimffxr9ow1uXYxsr4LHAcV58mLzhmwaeKvJ1pjLiE");
export const FEED_ID = Buffer.from("ef0d8b6fda2ceba41da15d4095d1da392a0d2f8ed0c6c7bc0f4cfac8c280b56d", "hex");
const SLOT_MS = 216n; // what mainnet runs at today
export const usd = (n: number) => BigInt(Math.round(n * 1e6));
export const money = (n: bigint) => (n < 0n ? "-$" : "$") + (Math.abs(Number(n)) / 1e6).toFixed(2);

/** Approved: fee 2, half-spread 10, +5 a second, prices up to 5 s old. The rest is proposed in SPEC.md or open. */
export const TERMS = {
  imBps: 3333n, mmBps: 2000n, liqFeeBps: 50n, tradeFeeBps: 2n, maxMoveBps: 6n, maxStaleness: 9000n, minMm: 1_000_000n,
  maxFrontBps: 5000n, fundingCfg: core.fundingCfg(5, 18_000),
};
export const QUOTE = { paused: false, halfSpreadBps: 10n, impactBps: 0n, maxFillQty: 10n ** 9n, maxAge: 5n, maxConfBps: 50n, staleCentiBps: 500n };
const WAIT = 2800n;

const here = (f: string) => new URL(f, import.meta.url);
const state = (k: PublicKey) => {
  const { account: a } = JSON.parse(readFileSync(here(`./state/${k.toBase58()}.json`), "utf8"));
  return { data: Buffer.from(a.data[0], "base64"), owner: PK(a.owner), lamports: BigInt(a.lamports) };
};

export type Sent = { ok: true; cu: bigint } | { ok: false; code: string; logs: string[] };

export class Chain {
  svm = new LiteSVM();
  payer = Keypair.generate();
  slot = 486_700_000n;
  t0 = 0n;
  largestCu = 0n;
  constructor() {
    for (const [name, id] of Object.entries(P)) this.svm.addProgramFromFile(id.toBase58() as any, here(`./programs/${name}.so`).pathname);
    for (const k of [USDC, PAWL, FEED]) { const s = state(k); this.put(k, s.data, s.owner, s.lamports); }
    this.t0 = this.account(FEED)!.readBigInt64LE(41 + 52) * 1000n;
    this.svm.airdrop(this.payer.publicKey.toBase58() as any, 10n ** 13n as any);
    this.wait(1n);
  }
  put(k: PublicKey, data: Buffer, owner: PublicKey, lamports = 10n ** 10n) {
    this.svm.setAccount({ address: k.toBase58(), data: new Uint8Array(data), executable: false, lamports, programAddress: owner.toBase58(), space: BigInt(data.length) } as any);
  }
  account(k: PublicKey): Buffer | null {
    const a = this.svm.getAccount(k.toBase58() as any) as any;
    return a.exists ? Buffer.from(a.data) : null;
  }
  wait(slots: bigint) {
    this.slot += slots;
    this.svm.warpToSlot(this.slot);
    const c = this.svm.getClock();
    c.unixTimestamp = this.time();
    this.svm.setClock(c);
  }
  time = () => (this.t0 + (this.slot - 486_700_000n) * SLOT_MS) / 1000n;
  send(steps: TransactionInstruction[], signers: Keypair[] = []): Sent {
    this.svm.expireBlockhash();
    const tx = new Transaction({ feePayer: this.payer.publicKey, recentBlockhash: this.svm.latestBlockhash() as string }).add(...steps);
    // an owner without a secret key is a program address: on mainnet its program signs for it, here nobody checks
    tx.sign(this.payer, ...signers.filter((k) => k.secretKey));
    const strict = signers.every((k) => k.secretKey);
    if (!strict) this.svm.withSigverify(false);
    const r = this.svm.sendTransaction(getTransactionDecoder().decode(tx.serialize({ requireAllSignatures: strict, verifySignatures: strict })) as any);
    if (r instanceof FailedTransactionMetadata) {
      const logs = r.meta().logs(), hex = [...logs.join("\n").matchAll(/custom program error: 0x([0-9a-f]+)/g)].pop();
      return { ok: false, code: hex ? String(parseInt(hex[1], 16)) : String(r.err()), logs };
    }
    const cu = r.computeUnitsConsumed();
    if (cu > this.largestCu) this.largestCu = cu;
    return { ok: true, cu };
  }
  must(what: string, steps: TransactionInstruction[], signers: Keypair[] = []) {
    const r = this.send(steps, signers);
    if (!r.ok) throw new Error(`${what}: refused with ${r.code}\n${r.logs.join("\n")}`);
    return r;
  }
  empty = (at: PublicKey, space: number, programId: PublicKey) => SystemProgram.createAccount({
    fromPubkey: this.payer.publicKey, newAccountPubkey: at, space, programId, lamports: Number(this.svm.minimumBalanceForRentExemption(BigInt(space))) });
  /** A token account with money from nowhere. Only possible on a local chain. */
  tokens(mint: PublicKey, owner: PublicKey, amount: bigint): PublicKey {
    const at = Keypair.generate().publicKey, d = Buffer.alloc(165);
    AccountLayout.encode({ mint, owner, amount, delegateOption: 0, delegate: PublicKey.default, state: 1, isNativeOption: 0, isNative: 0n,
      delegatedAmount: 0n, closeAuthorityOption: 0, closeAuthority: PublicKey.default }, d);
    this.put(at, d, TOKEN_PROGRAM, 2_039_280n);
    return at;
  }
  balance = (at: PublicKey) => this.account(at)!.readBigUInt64LE(64);
  supply = (mint: PublicKey) => this.account(mint)!.readBigUInt64LE(36);
  /** What Pyth says now. */
  pyth(price: number) {
    const d = this.account(FEED)!, e8 = BigInt(Math.round(price * 1e8)), t = this.time();
    d.writeBigInt64LE(e8, 41 + 32); d.writeBigUInt64LE(e8 / 2500n, 41 + 40);
    d.writeBigInt64LE(t, 41 + 52); d.writeBigInt64LE(t - 1n, 41 + 60); d.writeBigUInt64LE(this.slot, 41 + 84);
    this.put(FEED, d, state(FEED).owner);
  }
}

/** Somebody with a wallet and a portfolio. */
export interface Trader { name: string; key: Keypair; portfolio: PublicKey; usdc: PublicKey }

export class Exchange {
  c = new Chain();
  dex = Keypair.generate(); market = Keypair.generate(); oracle = Keypair.generate(); context = Keypair.generate();
  config = Keypair.generate(); quoteVault = Keypair.generate(); escrow = Keypair.generate();
  d: core.DexKeys = { program: P.core, dex: this.dex.publicKey, mint: USDC, vault: core.vaultOf(P.core, this.dex.publicKey) };
  pools: Record<insurance.PoolKind, insurance.PoolKeys>;
  k: reward.RewardKeys = { program: P.reward, config: this.config.publicKey, market: this.market.publicKey, quoteVault: this.quoteVault.publicKey,
    targetMint: PAWL, escrow: this.escrow.publicKey };
  feedPrice: number; seenAt = 0n;
  constructor(public price0: number, buffer: bigint, makerOwner: PublicKey, public terms = TERMS, sideUsd = 2_500, public auction = { epochSlots: 9000n, minBatch: 1_000_000n, rate: 1_000_000n, lowestRate: 1n }) {
    const { c, d } = this, me = c.payer.publicKey, m = this.market.publicKey;
    this.feedPrice = price0;
    const pool = (kind: insurance.PoolKind) => ({ program: P.insurance, kind, market: m, pool: insurance.poolOf(P.insurance, kind, m, WAIT, WAIT) });
    this.pools = { insurance: pool("insurance"), buffer: pool("buffer") };
    c.pyth(price0);
    c.must("exchange", [c.empty(d.dex, rec.DEX_SIZE, P.core), core.initDex(d, me, true)], [this.dex]);
    const payee = reward.authorityOf(P.reward, this.k.config);
    c.must("market", [c.empty(m, rec.MARKET_SIZE, P.core), c.empty(this.oracle.publicKey, rec.ADAPTER_SIZE, P.oracle),
      core.createMarket(d, m, adapter.authorityOf(P.oracle, this.oracle.publicKey), { ...terms, maxOi: BigInt(Math.round(sideUsd / price0 * 1e6)),
        rewardRecipient: payee, insuranceAuth: this.pools.insurance.pool, bufferAuth: this.pools.buffer.pool, rentTo: me }),
      adapter.initPyth(P.oracle, P.core, { adapter: this.oracle.publicKey, market: m, feed: FEED, feedId: FEED_ID, maxFeedAge: 60n, maxConfBps: 100n }),
    ], [this.market, this.oracle]);
    for (const p of Object.values(this.pools)) c.must(`${p.kind} pool`, [insurance.initPool(p, d, me, WAIT, WAIT)]);
    if (buffer > 0n) {
      const r = Keypair.generate();
      c.must("buffer money", [c.empty(r.publicKey, rec.RECEIPT_SIZE, P.insurance), insurance.deposit(this.pools.buffer, d,
        { receipt: r.publicKey, newReceipt: true, owner: me, tokens: c.tokens(USDC, me, buffer), amount: buffer, leastShares: 1n })], [r]);
    }
    const vault = (at: Keypair, mint: PublicKey) => [c.empty(at.publicKey, 165, TOKEN_PROGRAM), createInitializeAccount3Instruction(at.publicKey, mint, payee)];
    c.must("auction", [...vault(this.quoteVault, USDC), ...vault(this.escrow, PAWL), c.empty(this.k.config, rec.REWARD_SIZE, P.reward),
      reward.initReward(this.k, d, auction)], [this.config, this.quoteVault, this.escrow]);
    this.tick(price0);
    this.makerOwner = makerOwner;
  }
  makerOwner: PublicKey;
  makeQuotes(owner: Keypair) {
    const { c } = this;
    c.must("quotes", [c.empty(this.context.publicKey, rec.PROP_AMM_SIZE, P.propamm),
      initPropAmm(P.propamm, this.context.publicKey, owner.publicKey, QUOTE, P.oracle, [{ id: this.m().marketId, adapter: this.oracle.publicKey }])], [this.context, owner]);
  }
  m = () => rec.readMarket(this.c.account(this.market.publicKey)!);
  pf = (k: PublicKey) => rec.readPortfolio(this.c.account(k)!);
  crankSteps = () => [adapter.record(P.oracle, this.oracle.publicKey, FEED, adapter.FEED.pyth), adapter.crank(P.oracle, P.core, this.oracle.publicKey, this.market.publicKey)];
  /** Time passes, Pyth moves, a bot brings the price. */
  tick(price: number, slots = 2n) { this.feedPrice = price; this.c.wait(slots); this.c.pyth(price); this.seenAt = this.c.slot; return this.c.send(this.crankSteps()); }
  /** Ticks until the engine's price is Pyth's. Returns the slots it took. */
  catchUp(price: number): bigint {
    const from = this.c.slot;
    for (let i = 0; i < 5000; i++) { this.tick(price); if (Math.abs(Number(this.m().markPrice) / 1e6 - price) / price < 1e-5) break; }
    return this.c.slot - from;
  }
  join(name: string, usdc: bigint, deposit = usdc): Trader {
    const { c, d } = this, key = Keypair.generate(), p = Keypair.generate(), tokens = c.tokens(USDC, key.publicKey, usdc);
    c.must(`${name} joins`, [c.empty(p.publicKey, rec.PORTFOLIO_SIZE, P.core), core.initPortfolio(d, p.publicKey, key.publicKey),
      ...(deposit > 0n ? [core.depositCollateral(d, p.publicKey, key.publicKey, tokens, deposit)] : [])], [p, key]);
    return { name, key, portfolio: p.publicKey, usdc: tokens };
  }
  tradeStep = (t: Trader, maker: PublicKey, buys: boolean, sol: number, onlyReduce = false) => core.tradeWithMatcher(this.d, {
    takerKey: t.portfolio, taker: this.pf(t.portfolio), makerKey: maker, maker: this.pf(maker), matcherProgram: P.propamm,
    orders: [{ market: this.market.publicKey, marketId: this.m().marketId, takerBuys: buys, maxQty: BigInt(Math.round(sol * 1e6)), limit: buys ? 10n ** 12n : 1n, onlyReduce }] });
  /** The engine refuses a trade of a portfolio that has not seen the newest price, so both are refreshed first. */
  trade = (t: Trader, maker: PublicKey, buys: boolean, sol: number, onlyReduce = false) => this.c.send([
    this.refresh(t.portfolio), this.refresh(maker),
    adapter.record(P.oracle, this.oracle.publicKey, FEED, adapter.FEED.pyth), note(P.propamm, this.context.publicKey, this.oracle.publicKey, 0),
    this.tradeStep(t, maker, buys, sol, onlyReduce)], [t.key]);
  refresh = (k: PublicKey) => core.refresh(this.d, k, this.pf(k));
}
