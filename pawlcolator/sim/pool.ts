/**
 * The pool program's rules from ../Spec.lean, played by this script, to test the design. program.ts and later.ts test the program itself.
 * A plain key stands in for the pool's own address. Only the rules are ours: the money and trades are on the real programs.
 */
import { createTransferInstruction } from "@solana/spl-token";
import { Keypair, type PublicKey } from "@solana/web3.js";
import { core, rec, P, USDC, type Exchange } from "./chain.js";

export interface Rules { target: bigint; cap: bigint; wait: bigint; window: bigint; maxGapBps: bigint; maxAge: bigint }
export interface Join { amount: bigint; atLeast: bigint; ready: bigint; to: PublicKey }
export interface Ticket { shares: bigint; ready: bigint; to: PublicKey }
const refuse = (ok: boolean, why: string) => { if (!ok) throw new Error(why); };
export const why = (f: () => unknown): string => { try { f(); return "accepted"; } catch (e) { return (e as Error).message.split("\n")[0]; } };

export class Pool {
  key = Keypair.generate(); portfolio = Keypair.generate();
  account!: PublicKey; x!: Exchange;
  isOpen = false; live = 0n; queued = 0n; joins: Join[] = [];
  constructor(public rules: Rules) {}
  setUp(x: Exchange) {
    this.x = x; this.account = x.c.tokens(USDC, this.key.publicKey, 0n);
    x.makeQuotes(this.key);
    x.c.must("pool portfolio", [x.c.empty(this.portfolio.publicKey, rec.PORTFOLIO_SIZE, P.core),
      core.initPortfolio(x.d, this.portfolio.publicKey, this.key.publicKey)], [this.portfolio, this.key]);
  }
  shares = () => this.live + this.queued;
  held = () => this.x.c.balance(this.account);
  /** From the real portfolio. */
  read() {
    const p = this.x.pf(this.portfolio.publicKey);
    const cash = p.capital + p.totalLockedMm, owed = p.legs.reduce((s, l) => s + l.posPnl, 0n);
    return { free: p.capital, locked: p.totalLockedMm, margin: p.totalIm, cash, owed, value: cash + owed };
  }
  gapBps() { const m = Number(this.x.m().markPrice) / 1e6; return Math.abs(m - this.x.feedPrice) / this.x.feedPrice * 1e4; }
  private pay(from: PublicKey, to: PublicKey, owner: Keypair, n: bigint) { this.x.c.must("transfer", [createTransferInstruction(from, to, owner.publicKey, n)], [owner]); }
  /** `leaving`: with no position left there is only cash, so no price is needed. The market account may even be gone. */
  private priced(leaving = false) {
    if (leaving && this.x.pf(this.portfolio.publicKey).legs.length === 0) return;
    this.x.c.must("refresh", [this.x.refresh(this.portfolio.publicKey)]);
    refuse(this.x.c.slot - this.x.m().lastOracleSlot <= this.rules.maxAge && this.x.c.slot - this.x.seenAt <= this.rules.maxAge, "price too old");
    refuse(this.gapBps() <= Number(this.rules.maxGapBps), "engine price too far from Pyth");
  }
  deposit(from: PublicKey, owner: Keypair, n: bigint, atLeast = 1n): Join | null {
    if (!this.isOpen) {
      refuse(n > 0n && this.live + n <= this.rules.target, "over the target");
      this.pay(from, this.account, owner, n); this.live += n; return null;
    }
    refuse(n > 0n && atLeast > 0n, "nothing asked for");
    this.pay(from, this.account, owner, n);
    const j = { amount: n, atLeast, ready: this.x.c.slot + this.rules.wait, to: from }; this.joins.push(j); return j;
  }
  refund(to: PublicKey, n: bigint) {
    refuse(!this.isOpen && n > 0n && n <= this.live, "no refund after opening");
    this.pay(this.account, to, this.key, n); this.live -= n;
  }
  open() {
    refuse(!this.isOpen && this.live > 0n && this.live === this.rules.target, "target not reached");
    const { x } = this;
    x.c.must("open", [core.depositCollateral(x.d, this.portfolio.publicKey, this.key.publicKey, this.account, this.held()),
      core.setMatcher(P.core, this.portfolio.publicKey, this.key.publicKey, x.context.publicKey)], [this.key]);
    this.isOpen = true;
  }
  settle(j: Join): bigint {
    const now = this.x.c.slot;
    refuse(this.joins.includes(j), "not waiting"); refuse(j.ready <= now, "too early"); refuse(now <= j.ready + this.rules.window, "too late");
    refuse(this.x.m().status === 0 || this.x.m().status === 1, "market is over");
    this.priced();
    const { value } = this.read(), minted = j.amount * this.shares() / value;
    refuse(value + j.amount <= this.rules.cap, "over the cap"); refuse(minted >= j.atLeast, "fewer shares than asked for");
    this.x.c.must("settle", [core.depositCollateral(this.x.d, this.portfolio.publicKey, this.key.publicKey, this.account, j.amount)], [this.key]);
    this.live += minted; this.joins = this.joins.filter((k) => k !== j); return minted;
  }
  takeBack(j: Join) {
    refuse(this.joins.includes(j) && j.ready + this.rules.window < this.x.c.slot, "still in its window");
    this.pay(this.account, j.to, this.key, j.amount); this.joins = this.joins.filter((k) => k !== j);
  }
  request(n: bigint, to: PublicKey): Ticket {
    refuse(this.isOpen && n > 0n && n <= this.live, "not that many shares");
    this.live -= n; this.queued += n; return { shares: n, ready: this.x.c.slot + this.rules.wait, to };
  }
  exit(t: Ticket, n = t.shares): bigint {
    const now = this.x.c.slot;
    refuse(n > 0n && n <= t.shares, "not that many shares"); refuse(t.ready <= now, "too early"); refuse(now <= t.ready + this.rules.window, "too late");
    this.priced(true);
    const s = this.read(), pay = s.cash * n / this.shares();
    refuse(pay > 0n && pay <= s.free && s.margin <= s.cash - pay, "money is behind open trades");
    // the engine's own rule is asked too: it must agree with the model
    this.x.c.must("exit", [this.x.refresh(this.portfolio.publicKey),
      core.withdrawCollateral(this.x.d, this.portfolio.publicKey, this.x.pf(this.portfolio.publicKey), t.to, pay)], [this.key]);
    this.queued -= n; t.shares -= n; return pay;
  }
}
