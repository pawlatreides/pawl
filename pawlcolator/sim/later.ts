/** The pool program after opening: deposits that wait, exits, gains, losses, a crash and a dead price feed. */
import { Keypair, PublicKey } from "@solana/web3.js";
import { P, PAWL, USDC, core, money, usd } from "./chain.js";
import { TOKEN_PROGRAM } from "./vendor/percolator-next/wire.js";
import { CLOCK, ID, TARGET, World, done, must, no, ok, u64 } from "./world.js";
const WAIT = 400_000n, WINDOW = 100_000n;

const a = new World(), { x, c } = a, some = Keypair.generate().publicKey.toBuffer();
must("set-up", a.setUp());
const ann = a.person(usd(2_250)), bob = a.person(usd(2_250)), cy = a.person(usd(15_000)), eve = a.person(usd(25));
no("a waiting deposit before opening", a.join(cy, usd(1)).out, 603);
must("ann $1,750", a.deposit(ann, usd(1_750))); must("bob $750", a.deposit(bob, usd(750)));
no("an exit request before opening", a.ask(ann, 1n), 603);
must("open", a.open());
x.context = a.quote;
const tom = x.join("tom", usd(750)), sam = x.join("sam", usd(750)), maker = a.portfolio.publicKey;
/** A long wait with a live price: a bot posts it every 2,000 slots, then at the end. */
const wait = (slots: bigint, price: number) => { for (let i = 0n; i < slots; i += 2_000n) x.tick(price, 2_000n); x.catchUp(price); };

console.log("-- a deposit that waits");
must("tom buys 12.5 SOL from the pool", x.trade(tom, maker, true, 12.5));
no("a deposit of nothing", a.join(cy, 0n).out, 606);
no("a deposit that accepts nothing", a.join(cy, 1n, 0n).out, 616);
no("a deposit into another account", a.join(cy, 1n, 1n, { money: eve.tokens }).out, 607);
no("a deposit in another currency", a.join(cy, 1n, 1n, { mint: PAWL }).out, 602);
const j1 = a.join(cy, usd(1_250), usd(1_000)), j2 = a.join(cy, usd(11_250)), j3 = a.join(cy, usd(25), usd(50)), j4 = a.join(cy, usd(1.75));
must("cy's $1,250 waits", j1.out); must("one that is too large", j2.out); must("one that asks for too much", j3.out); must("one that nobody will settle", j4.out);
ok("traders cannot reach it", c.balance(a.moneyAt) === usd(12526.75));
no("settled too early", a.settle(j1.receipt.publicKey), 611);
no("taken back too early", a.takeBack(j1), 612);
no("a receipt used as a waiting deposit", a.settle(ann.receipt.publicKey), 100);
no("a waiting deposit used as a receipt", a.ask(j1, 1n), 100);

console.log("-- SOL falls 5%: the pool, which is short, has unpaid gains");
wait(WAIT, 57);
c.must("refresh", [x.refresh(maker)]);
const w0 = a.worth(), L0 = a.read().live;
ok("there are unpaid gains", w0.value > w0.cash || w0.cash > TARGET, `cash ${money(w0.cash)}, with unpaid gains ${money(w0.value)}`);
{ const J = j1.receipt.publicKey, S = (ch: Record<string, PublicKey>) => a.settle(J, ch), z = Buffer.alloc(0);
  no("into another portfolio", S({ portfolio: tom.portfolio }), 607);
  no("with another market", S({ mkt: a.forged(x.market.publicKey, P.core, 0, z) }), 607);
  no("with another price adapter", S({ adapter: a.forged(x.oracle.publicKey, P.oracle, 336, u64(1n)) }), 607);
  no("with other money of the pool", S({ money: c.tokens(USDC, a.pool, usd(12_500)) }), 607);
  no("on a deposit of another pool", a.bent(J, ID, 8, some, () => a.settle(J)), 605);
  no("in a market that winds down", a.bent(x.market.publicKey, P.core, 4, Buffer.from([1]), () => a.settle(J, {}, false)), 600);
  for (const place of [1, 2, 3, 4, 5, 6, 7]) no(`with a position in place ${place}`, a.bent(maker, P.core, 136 + 96 * place, Buffer.from([1]), () => a.settle(J, {}, false)), 613);
  no("over the cap", a.settle(j2.receipt.publicKey), 615);
  no("for fewer shares than asked for", a.settle(j3.receipt.publicKey), 616);
  x.tick(57.02, 2n); no("without a refresh", a.settle(J, {}, false), 613); x.catchUp(57);
  x.tick(58, 2n); no("while the engine still lags Pyth", a.settle(J), 614); x.catchUp(57);
  c.wait(71n); no("at an old price", a.settle(J), 613); x.tick(57);
  no("at an old Pyth price that somebody just looked at again", a.bent(x.oracle.publicKey, P.oracle, 352, u64(c.time() - 16n), () => a.settle(J)), 613);
  no("with another clock", S({ clock: a.forged(CLOCK, P.core, 0, z) }), 607);
  no("at an old engine price", a.bent(x.market.publicKey, P.core, 288, u64(c.slot - 71n), () => a.settle(J, {}, false)), 613);
  no("at a price from the future", a.bent(x.market.publicKey, P.core, 288, u64(c.slot + 5n), () => a.settle(J, {}, false)), 613);
  no("for a dust deposit that buys no share", a.bent(J, ID, 72, u64(1n), () => a.bent(J, ID, 80, u64(0n), () => a.settle(J))), 616);
  no("with a market that another program made", (() => { const m = x.market.publicKey, d = Buffer.from(c.account(m)!); c.put(m, d, ID); const o = a.settle(J, {}, false); c.put(m, d, P.core); return o; })(), 600);
  no("with a price that is not usable", a.bent(x.oracle.publicKey, P.oracle, 320, u64(0n), () => a.settle(J)), 613); }
c.must("refresh", [x.refresh(maker)]);
const w1 = a.worth(), L1 = a.read().live;
must("anybody settles", a.settle(j1.receipt.publicKey));
const got = a.shares(j1), w2 = a.worth(), L2 = a.read().live;
ok("shares at today's value, rounded down", got === usd(1_250) * L1 / w1.value, `${Number(got) / 1e6} shares`);
ok("nobody else lost by it", w2.cash * L1 >= w1.cash * L2 - 0n && w2.value * L1 >= w1.value * L2);
no("settled twice", a.settle(j1.receipt.publicKey), 100);

console.log("-- leaving");
no("asking for nothing", a.ask(ann, 0n), 606); no("asking for more than you have", a.ask(ann, usd(1750.25)), 606);
no("eve asks with ann's receipt", a.ask({ ...ann }, 1n, eve.key), 605); no("without a signature", a.ask(ann, 1n, null), "MissingRequiredSignature");
no("on a receipt of another pool", a.bent(ann.receipt.publicKey, ID, 8, some, () => a.ask(ann, 1n)), 605);
no("leaving without asking", a.exit(ann, 1n), 606);
must("ann asks to leave with 1,500", a.ask(ann, usd(1_500)));
no("too early", a.exit(ann, usd(1_500)), 611);
wait(WINDOW - 60_000n, 57);
no("j3 is not late yet", a.takeBack(j3), 612);
wait(62_000n, 57);
no("a late settle", a.settle(j4.receipt.publicKey), 612);
{ const before = c.balance(cy.tokens);
  no("eve takes cy's late deposit", a.takeBack({ ...j2, tokens: eve.tokens }, {}, null), "MissingRequiredSignature");
  no("eve signs as herself", a.takeBack({ ...j2, tokens: eve.tokens }, { owner: eve.key.publicKey }, eve.key), 605);
  no("from another account of the pool", a.takeBack(j2, { money: c.tokens(USDC, a.pool, usd(12_500)) }), 607);
  no("in another currency", a.takeBack(j2, { mint: PAWL }), 602);
  no("a deposit of another pool", a.bent(j2.receipt.publicKey, ID, 8, some, () => a.takeBack(j2)), 605);
  must("cy gets the large one back", a.takeBack(j2)); must("and the picky one", a.takeBack(j3)); must("and the forgotten one", a.takeBack(j4));
  no("twice", a.takeBack(j2), 100);
  ok("all of it, to the unit", c.balance(cy.tokens) - before === usd(11276.75) && c.balance(a.moneyAt) === 0n); }
wait(WAIT - WINDOW, 57);
{ const z = Buffer.alloc(0), n = usd(250);
  no("from another portfolio", a.exit(ann, n, 1n, { portfolio: tom.portfolio }), 607);
  no("with another market", a.exit(ann, n, 1n, { mkt: a.forged(x.market.publicKey, P.core, 0, z) }), 607);
  no("with another adapter", a.exit(ann, n, 1n, { adapter: a.forged(x.oracle.publicKey, P.oracle, 336, u64(1n)) }), 607);
  no("on a receipt of another pool", a.bent(ann.receipt.publicKey, ID, 8, some, () => a.exit(ann, n)), 605);
  no("eve signs", a.exit({ ...ann, tokens: eve.tokens }, n, 1n, { owner: eve.key.publicKey }, true, eve.key), 605);
  no("nobody signs", a.exit({ ...ann, tokens: eve.tokens }, n, 1n, {}, true, null), "MissingRequiredSignature");
  no("nothing", a.exit(ann, 0n), 606); no("more than asked for", a.exit(ann, usd(1500.25)), 606);
  no("for more money than there is", a.exit(ann, n, usd(500)), 616);
  no("more than the receipt has", a.bent(ann.receipt.publicKey, ID, 72, u64(1n), () => a.exit(ann, n)), 606);
  no("more than the pool has", a.bent(a.pool, ID, 8, u64(1n), () => a.exit(ann, n)), 606);
  no("a share that is worth nothing", a.bent(a.pool, ID, 8, u64(1n << 60n), () => a.exit(ann, 1n, 0n)), 616);
  no("with a market that is gone, while a trade is open", a.bent(maker, P.core, 0, Buffer.alloc(0), () => { const m = x.market.publicKey, d = Buffer.from(c.account(m)!); c.put(m, Buffer.alloc(0), P.core); const o = a.exit(ann, n, 1n, {}, false); c.put(m, d, P.core); return o; }), 600);
  no("with an adapter that is gone", (() => { const m = x.oracle.publicKey, d = Buffer.from(c.account(m)!); c.put(m, Buffer.alloc(0), P.oracle); const o = a.exit(ann, n); c.put(m, d, P.oracle); return o; })(), 600);
  no("an unopened pool", a.bent(a.pool, ID, 5, Buffer.from([0]), () => a.exit(ann, n)), 603);
  c.wait(71n); no("at an old price", a.exit(ann, n), 613); x.tick(57);
  x.tick(58, 2n); no("while the engine lags", a.exit(ann, n), 614); x.catchUp(57); }
c.must("refresh", [x.refresh(maker)]);
{ const w = a.worth(), L = a.read().live, before = c.balance(ann.tokens);
  must("ann takes 1,500 shares out", a.exit(ann, usd(1_500)));
  const paid = c.balance(ann.tokens) - before, after = a.worth();
  ok("paid by the formula", paid === w.cash * usd(1_500) / L, money(paid));
  ok("those who stay did not lose", after.cash * L >= w.cash * a.read().live);
  no("the same request again", a.exit(ann, 1n), 606);
  ok("250 shares left", a.shares(ann) === usd(250)); }

console.log("-- open trades hold the pool's money");
must("sam buys 10 SOL more", x.trade(sam, maker, true, 10));
must("bob asks for everything", a.ask(bob, usd(750))); must("cy too", a.ask(j1, got)); must("ann too", a.ask(ann, usd(250)));
wait(WAIT, 57);
{ const p = x.pf(maker), free = p.capital + p.totalLockedMm - 2n * p.totalIm;
  console.log(`     the pool has ${money(p.capital + p.totalLockedMm)}, open trades need ${money(p.totalIm)}, so ${money(free)} may leave`); }
must("bob leaves", a.exit(bob, usd(750)));
no("cy may not leave the others with the risk", a.exit(j1, got), 619);
must("cy takes half", a.exit(j1, got / 2n));
no("a request that ran out", (wait(WINDOW + 1_000n, 57), a.exit(ann, usd(250))), 612);

console.log("-- the price feed dies for good, with trades open");
c.wait(9_100n);
c.must("the market winds down", [core.startWindDown(P.core, x.market.publicKey)], []);
for (const p of [tom.portfolio, sam.portfolio, maker]) { c.send([x.refresh(p)]); c.must("closed at the last price", [core.clearPosition(P.core, x.market.publicKey, p)], []); }
c.must("the market is ended", [core.resolveMarket(P.core, x.market.publicKey)], []);
for (const p of [tom.portfolio, sam.portfolio, maker]) for (const l of x.pf(p).legs) if (l.active) c.must("position closed", [core.claimResolved(P.core, x.market.publicKey, p, l.place)]);
ok("no position is left", x.pf(maker).totalMm === 0n);
must("cy asks again", a.ask(j1, a.shares(j1))); must("ann asks again", a.ask(ann, usd(250)));
c.wait(WAIT);
c.put(x.market.publicKey, Buffer.alloc(0), PublicKey.default, 0n); // as if the market were deleted
must("ann leaves without any market", a.exit(ann, usd(250), 1n, {}, false));
must("cy is last", a.exit(j1, a.shares(j1), 1n, {}, false));
ok("nothing is left behind", a.read().live === 0n && a.worth().cash === 0n, money(a.worth().cash));

console.log("-- the pool has closed its trade, and the loser has not paid yet");
{ const b = new World(), X = b.x; must("set-up", b.setUp()); const p = b.person(usd(5_000)); must("deposit", b.deposit(p, usd(2_500))); must("open", b.open()); X.context = b.quote;
  const l = X.join("l", usd(1_000)), m = X.join("m", usd(1_000)), me = b.portfolio.publicKey, w8 = (n: bigint) => { for (let i = 0n; i < n; i += 2_000n) X.tick(57, 2_000n); X.catchUp(57); };
  must("l buys 40 SOL", X.trade(l, me, true, 40)); const j = b.join(p, usd(25)); must("a deposit waits", j.out); X.catchUp(57);
  b.c.must("refresh m", [X.refresh(m.portfolio)]); must("m sells 40 SOL", X.trade(m, me, false, 40));
  // l is not refreshed: the pool's gain stays unpaid
  w8(WAIT); const leg = X.pf(me).legs[0]; ok("the pool has no trade, only an unpaid gain", leg !== undefined && leg.rawBasis === 0n && leg.posPnl > 0n, leg && money(leg.posPnl));
  const v = b.worth().value, L = b.read().live; must("the deposit settles", b.settle(j.receipt.publicKey)); ok("and pays for that gain", b.shares(j) === usd(25) * L / v); }
done();
