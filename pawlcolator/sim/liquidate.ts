/** Can a keeper with little money take a losing trade and sell it to the pool in the same transaction? `npm run liquidate` */
import { P, FEED, core, money, usd } from "./chain.js";
import * as adapter from "./vendor/percolator-next/adapter.js";
import { note } from "./vendor/percolator-next/prop-amm.js";
import { World, must, ok, done } from "./world.js";
const DROP = Number(process.env.DROP ?? 0.35), PIECE = Number(process.env.PIECE ?? 5); // SOL for each transaction
for (const capital of process.env.CAPITAL ? [Number(process.env.CAPITAL)] : [150]) {
  const a = new World(), { x, c } = a, me = a.portfolio.publicKey; must("set-up", a.setUp());
  const lp = a.person(usd(5_000)); must("deposit", a.deposit(lp, usd(2_500))); must("open", a.open()); x.context = a.quote;
  const bob = x.join("bob", usd(800)), kim = x.join("kim", usd(capital)); must("bob buys 37.5 SOL ($2,250) with $800", x.trade(bob, me, true, 37.5));
  let p = 60, taken = 0, n = 0, code = "";

  for (let i = 0; i < 900; i++) {
    p = Math.max(p * 0.9994, 60 * (1 - DROP)); x.tick(p);
    const l = x.pf(bob.portfolio).legs[0]; if (!l) break;
    // the taker's portfolio is read after the takeover, so the closing trade names the market that it will have by then
    const take = core.takeover(x.d, { market: x.market.publicKey, loserKey: bob.portfolio, loser: x.pf(bob.portfolio), takerKey: kim.portfolio, taker: x.pf(kim.portfolio), contracts: BigInt(PIECE * 1e6) });
    const r = c.send([x.refresh(bob.portfolio), x.refresh(kim.portfolio), x.refresh(me), adapter.record(P.oracle, x.oracle.publicKey, FEED, adapter.FEED.pyth), note(P.propamm, x.context.publicKey, x.oracle.publicKey, 0), take, x.tradeStep(kim, me, false, PIECE, true)], [kim.key]);
    if (r.ok) { n++; taken = p; } else if (!r.ok) code = r.code;
    if (process.env.SHOW && r.ok) console.log('   took at', p.toFixed(2), 'bob has', Number(l.rawBasis) / 1e6, 'keeper legs', x.pf(kim.portfolio).legs.length);
  }
  c.send([x.refresh(kim.portfolio)]); const k = x.pf(kim.portfolio), v = k.capital + k.totalLockedMm;
  ok(`with $${capital}: ${n} pieces of ${PIECE} SOL, last at $${taken.toFixed(2)}, last refusal ${code || "none"}`, n > 0, `keeper $${capital} -> ${money(v)}, still holds ${k.legs.length} trades; bob keeps ${x.pf(bob.portfolio).legs.length ? Number(x.pf(bob.portfolio).legs[0].rawBasis) / 1e6 : 0} SOL; buffer ${money(x.m().buffer)}`);
}
done();
