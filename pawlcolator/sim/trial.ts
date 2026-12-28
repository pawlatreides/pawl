/** One whole life of the small trial copy, with the amounts that we will use on mainnet. `npm run trial` */
import { P, core, money, usd } from "./chain.js";
import { TRIAL, World, done, must, no, ok } from "./world.js";
if (!TRIAL) throw new Error("run it with `npm run trial`");
const a = new World(), { x, c } = a, me = a.portfolio.publicKey, WAIT = 10_000n;
const wait = (n: bigint, price: number) => { for (let i = 0n; i < n; i += 1_000n) x.tick(price, 1_000n); x.catchUp(price); c.must("refresh", [x.refresh(me)]); };
must("set-up", a.setUp()); const us = a.person(usd(150));
no("more than $100 before opening", a.deposit(us, usd(101)), 604);
must("$100", a.deposit(us, usd(100))); must("a refund", a.refund(us, usd(100)));
const we = a.person(usd(150)); must("$100 again", a.deposit(we, usd(100))); must("open", a.open()); x.context = a.quote;
const t = x.join("t", usd(45)); must("we buy 1 SOL", x.trade(t, me, true, 1)); no("over the limit", x.trade(t, me, true, 1.5), 114);
const j = a.join(we, usd(20)); must("a deposit of $20 waits", j.out); wait(WAIT, 61); must("it settles", a.settle(j.receipt.publicKey));
c.must("refresh", [x.refresh(t.portfolio)]); must("we close the trade", x.trade(t, me, false, 1));
must("ask to leave", a.ask(we, usd(100))); must("and with the other receipt", a.ask(j, a.shares(j))); wait(WAIT, 61);
c.must("refresh", [x.refresh(t.portfolio), x.refresh(me)]);
must("leave", a.exit(we, usd(100))); must("leave", a.exit(j, a.shares(j)));
ok("the pool is empty", a.read().live === 0n, `left behind ${money(a.worth().cash)}`);
void P; void core; done();
