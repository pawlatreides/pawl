/** The full flow on the real programs: `npm run flow`. */
import { Keypair } from "@solana/web3.js";
import { Exchange, P, PAWL, TERMS, USDC, core, money, rec, reward, usd } from "./chain.js";
import { Pool, why } from "./pool.js";

let passed = 0, failed = 0;
const check = (what: string, ok: boolean, seen: unknown = "") => { ok ? passed++ : failed++; console.log(`  ${ok ? "ok  " : "FAIL"} ${what}${seen === "" ? "" : `  [${seen}]`}`); };
const part = (s: string) => console.log(`\n${s}`);
const near = (a: bigint, b: bigint, by = 10n) => a - b <= by && b - a <= by;
const show = (r: { ok: boolean; code?: string }) => r.ok ? "accepted" : `refused, code ${(r as any).code}`;

const PRICE = 58.4668, WAIT = 400_000n;
const pool = new Pool({ target: usd(2_500), cap: usd(12_500), wait: WAIT, window: 100_000n, maxGapBps: 10n, maxAge: 70n });
// a small auction is allowed here, because this test trades little
const x = new Exchange(PRICE, usd(500), pool.key.publicKey, TERMS, 2_500, { epochSlots: 9000n, minBatch: 100_000n, rate: 1_000_000n, lowestRate: 1n }), { c } = x;
pool.setUp(x);
const maker = pool.portfolio.publicKey, value = () => { c.must("refresh", [x.refresh(maker)]); return pool.read(); };
const person = (n: number) => { const key = Keypair.generate(); return { key, usdc: c.tokens(USDC, key.publicKey, usd(n)) }; };

part("1. Before opening");
const ann = person(1_500), ben = person(1_000), cat = person(750);
pool.deposit(ann.usdc, ann.key, usd(1_500)); pool.deposit(cat.usdc, cat.key, usd(750));
check("cannot open early", why(() => pool.open()) === "target not reached");
check("cannot go over the target", why(() => pool.deposit(ben.usdc, ben.key, usd(1_000))) === "over the target");
pool.refund(cat.usdc, usd(750));
check("a full refund before opening", c.balance(cat.usdc) === usd(750), money(c.balance(cat.usdc)));
const early = x.join("early", usd(125));
check("nobody can trade with the pool yet", !x.trade(early, maker, true, 1).ok);
pool.deposit(ben.usdc, ben.key, usd(1_000)); pool.open();
check("opens at exactly $2,500", pool.read().cash === usd(2_500) && pool.held() === 0n, money(pool.read().cash));

part("2. Trading");
x.tick(PRICE);
const tom = x.join("tom", usd(300)), sue = x.join("sue", usd(250));
const m0 = x.m();
let r = x.trade(tom, maker, true, 12.5); // about $730.75
check("tom buys 12.5 SOL from the pool", r.ok, show(r));
const notional = 12.5 * PRICE, fees = x.m().rewardAccrued - m0.rewardAccrued;
check("both sides pay the 0.02% fee into the PAWL auction", near(fees, usd(notional * 0.0004), 20n), `${money(fees)} on ${money(usd(notional))}`);
const after = value();
check("the spread covers the pool's own fee: the fill costs it only rounding", after.value >= usd(2_500) - 20n, `pool ${money(after.value)}, of which unpaid ${money(after.owed)}`);
check("3x is the most", !x.trade(sue, maker, false, 13).ok && x.trade(sue, maker, false, 12).ok, "13 SOL on $250 refused, 12 accepted");
const whale = x.join("whale", usd(5_000));
r = x.trade(whale, maker, true, 50);
check("the limit on open trades holds", !r.ok, show(r));
{
  const v0 = value().value; x.tick(PRICE); r = x.trade(whale, maker, true, 1); const back = x.trade(whale, maker, false, 1, true);
  const w = x.pf(whale.portfolio); c.must("refresh", [x.refresh(whale.portfolio)]);
  const cost = usd(5_000) - (x.pf(whale.portfolio).capital + x.pf(whale.portfolio).totalLockedMm);
  check("opening and closing with a new price costs a trader about 0.22%", r.ok && back.ok && Math.abs(Number(cost) / 1e6 / PRICE - 0.0022) < 0.0002, `${(Number(cost) / 1e4 / PRICE).toFixed(3)}%, ${show(r)}, ${show(back)}`);
}

part("3. Price moves, deposits and exits while trades are open");
const slots = x.catchUp(PRICE * 0.97);
console.log(`  note a 3% move reaches the engine after ${slots} slots (${(Number(slots) * 0.216).toFixed(0)} s) with a price every 2 slots`);
for (const t of [tom, sue]) c.must("refresh", [x.refresh(t.portfolio)]);
let v = value();
console.log(`  note pool: cash ${money(v.cash)}, unpaid gains ${money(v.owed)}, free ${money(v.free)}, margin ${money(v.margin)}`);
const dan = person(1_250), v1 = pool.read(), s1 = pool.shares();
const j = pool.deposit(dan.usdc, dan.key, usd(1_250), usd(1_000))!;
check("a deposit after opening waits outside the engine", pool.held() === usd(1_250) && pool.read().value === v1.value);
const t1 = pool.request(usd(750), ann.usdc);
check("no early settling, no early exit", why(() => pool.settle(j)) === "too early" && why(() => pool.exit(t1)) === "too early");
c.wait(WAIT);
let old = why(() => pool.settle(j));
check("with an old price nothing is settled", old === "price too old", old);
x.catchUp(PRICE * 0.97);
const before = value(), sBefore = pool.shares(), minted = pool.settle(j), now = value();
check("dan gets shares at the later price", minted * before.value / sBefore <= usd(1_250), `${(Number(minted) / 1e6).toFixed(2)} shares`);
check("nobody who was in lost by it", before.cash * pool.shares() <= now.cash * sBefore && before.value * pool.shares() <= now.value * sBefore);
const c0 = value().cash, sh0 = pool.shares(), paid = pool.exit(t1);
check("ann exits 750 shares while trades are open", c.balance(ann.usdc) === paid, money(paid));
check("those who stay did not lose by it", c0 * pool.shares() <= value().cash * sh0);
x.tick(PRICE * 0.97); 
const t2 = pool.request(usd(25), ann.usdc); c.wait(WAIT); x.tick(PRICE * 0.95);
check("an exit is refused while the engine price lags", why(() => pool.exit(t2)) === "engine price too far from Pyth", `${pool.gapBps().toFixed(0)} bps apart`);
const lag = x.catchUp(PRICE * 0.95);
check("and works once it has caught up", why(() => pool.exit(t2)) === "accepted", `${(Number(lag) * 0.216).toFixed(0)} s later`);
{
  const e = person(250), late = pool.deposit(e.usdc, e.key, usd(250), usd(250_000))!;
  c.wait(WAIT + 100_001n); pool.takeBack(late);
  check("a deposit that was not settled comes back in full", c.balance(e.usdc) === usd(250));
}

/** A new exchange with a $2,500 pool that is open. */
function fresh() {
  const q = new Pool(pool.rules), y = new Exchange(PRICE, usd(500), q.key.publicKey);
  q.setUp(y);
  const lp = Keypair.generate(), lpT = y.c.tokens(USDC, lp.publicKey, usd(2_500));
  q.deposit(lpT, lp, usd(2_500)); q.open(); y.tick(PRICE);
  return { q, y, lpT, maker: q.portfolio.publicKey };
}

part("4. Exits blocked by open trades, at the worst: all open trades on one side");
{
  const { q, y, lpT, maker } = fresh(), big = y.join("big", usd(1_000));
  r = y.trade(big, maker, true, 42.5);
  const all = q.request(q.live, lpT);
  y.c.wait(WAIT); y.catchUp(PRICE); y.c.must("refresh", [y.refresh(maker)]);
  const s = q.read(), res = why(() => q.exit(all));
  check("everybody leaving at once is blocked", r.ok && res === "money is behind open trades", `${show(r)}; ${money(s.margin)} of ${money(s.cash)} has to stay`);
  const n = all.shares * (s.cash - s.margin) / s.cash - 100n;
  let paid2 = 0n;
  const got = why(() => { paid2 = q.exit(all, n); });
  check("the rest can leave", got === "accepted", `${money(paid2)} paid`);
  y.catchUp(PRICE * 1.02);
  r = y.trade(big, maker, false, 42.5, true);
  check("traders can still close after most of the pool has left", r.ok, show(r));
}

part("5. A trader goes broke");
{
  const y = new Exchange(PRICE, usd(500), pool.key.publicKey), q = new Pool({ ...pool.rules, target: usd(2_500) }); q.setUp(y);
  const lp = { key: Keypair.generate() }, lpT = y.c.tokens(USDC, lp.key.publicKey, usd(2_500));
  q.deposit(lpT, lp.key, usd(2_500)); q.open(); y.tick(PRICE);
  const bob = y.join("bob", usd(260)), kim = y.join("keeper", usd(750));
  const o = y.trade(bob, q.portfolio.publicKey, true, 12.5);
  check("bob opens 12.5 SOL with $260", o.ok, show(o));
  const step = () => core.takeover(y.d, { market: y.market.publicKey, loserKey: bob.portfolio, loser: y.pf(bob.portfolio), takerKey: kim.portfolio, taker: y.pf(kim.portfolio) });
  const tryIt = () => y.c.send([y.refresh(bob.portfolio), y.refresh(kim.portfolio), step()], [kim.key]);
  check("a healthy position cannot be taken", !tryIt().ok);
  let p = PRICE, took = "never";
  for (let i = 0; i < 4000 && took === "never"; i++) { p = Math.max(p * 0.9994, PRICE * 0.8); y.tick(p); if (i % 5 === 0 && y.pf(bob.portfolio).legs.length && tryIt().ok) took = `${((1 - p / PRICE) * 100).toFixed(1)}% down`; }
  check("a keeper takes it over in time", took !== "never", took);
  check("the buffer lost nothing", y.m().buffer === usd(500), money(y.m().buffer));
}

part("6. A crash with nobody watching");
for (const buffer of [500, 0]) {
  const y = new Exchange(PRICE, usd(buffer), pool.key.publicKey), q = new Pool(pool.rules); q.setUp(y);
  const lp = Keypair.generate(), lpT = y.c.tokens(USDC, lp.publicKey, usd(2_500)); q.deposit(lpT, lp, usd(2_500)); q.open(); y.tick(PRICE);
  const bob = y.join("bob", usd(260)); const o = y.trade(bob, q.portfolio.publicKey, true, 12.5);
  y.catchUp(PRICE * 0.55);
  const cb = y.c.send([core.closeBroke(y.d, bob.portfolio, y.pf(bob.portfolio))]);
  const m = y.m(); y.c.send([y.refresh(q.portfolio.publicKey)]); const s = q.read();
  console.log(`  note buffer $${buffer}: ${show(o)}, close ${show(cb)}; market status ${m0.status} -> ${m.status}, buffer now ${money(m.buffer)}, pool ${money(s.value)} (unpaid ${money(s.owed)})`);
  check(buffer ? "with a buffer the market lives on" : "without one the market closes for good", buffer ? m.status === m0.status : m.status !== m0.status);
}

part("6b. Racing the slow engine price");
{
  const results: number[] = [];
  for (const jump of [0.03, -0.03, 0.005]) {
    const { y, maker } = fresh(), eve = y.join("eve", usd(750));
    y.tick(PRICE * (1 + jump));
    const a = y.trade(eve, maker, jump > 0, 25);
    y.catchUp(PRICE * (1 + jump));
    const b = y.trade(eve, maker, jump < 0, 25, true);
    y.c.must("refresh", [y.refresh(maker)]); y.c.must("refresh", [y.refresh(eve.portfolio)]);
    const p = y.pf(eve.portfolio), won = Number(p.capital + p.totalLockedMm + p.legs.reduce((s, l) => s + l.posPnl, 0n) - usd(750)) / 1e6;
    console.log(`  note Pyth jumps ${jump * 100}%: open ${show(a)}, close ${show(b)}, result $${won.toFixed(2)}`);
    results.push(won);
  }
  check("trading before the engine catches up with Pyth does not pay", results.every((w) => w <= 0));
}

part("7. Fees burn PAWL");
{
  x.catchUp(PRICE); const k = x.k, bot = Keypair.generate(), pawl = c.tokens(PAWL, bot.publicKey, usd(250)), cash = c.tokens(USDC, bot.publicKey, 0n);
  const pot = x.m().rewardAccrued, supply = c.supply(PAWL), epoch = Keypair.generate(), bid = Keypair.generate();
  const st = c.send([c.empty(epoch.publicKey, rec.EPOCH_SIZE, P.reward), reward.startEpoch(k, x.d, epoch.publicKey)], [epoch]);
  check("anybody starts an auction of the fees", st.ok, `${show(st)}, ${money(pot)} for sale`);
  c.must("bid", [c.empty(bid.publicKey, rec.BID_SIZE, P.reward), reward.submitBid(k, { epoch: epoch.publicKey, receipt: bid.publicKey, newReceipt: true, bidder: bot.publicKey, tokens: pawl, amount: usd(12.5) })], [bid, bot]);
  check("it cannot be ended early", !c.send([reward.settleEpoch(k, epoch.publicKey)]).ok);
  c.wait(x.auction.epochSlots + 1n);
  c.must("settle", [reward.settleEpoch(k, epoch.publicKey)]);
  check("the PAWL that was bid is burned", supply - c.supply(PAWL) === usd(12.5), `supply ${Number(supply) / 1e6} -> ${Number(c.supply(PAWL)) / 1e6}`);
  c.must("claim", [reward.claimQuote(k, USDC, { epoch: epoch.publicKey, receipt: bid.publicKey, bidder: bot.publicKey, tokens: cash })], [bot]);
  check("the bidder gets the USDC", c.balance(cash) > 0n && c.balance(cash) <= pot, `${money(c.balance(cash))} of ${money(pot)}`);
}

console.log(`\n${passed} passed, ${failed} failed. Largest transaction: ${c.largestCu} compute units.`);
process.exit(failed ? 1 : 0);
