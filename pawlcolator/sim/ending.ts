/**
 * The feed dies for good while trades are open. Can depositors still get their money? `npm run ending`. Local copy only.
 * The pool's owner here is a program address (no secret key), as it will be in the real program.
 */
import { Keypair } from "@solana/web3.js";
import { PublicKey } from "@solana/web3.js";
import { Exchange, P, USDC, core, money, usd, type Sent } from "./chain.js";
import { Pool, why } from "./pool.js";

let bad = 0;
const check = (ok: boolean, what: string, more = "") => { if (!ok) bad++; console.log(`${ok ? "ok  " : "FAIL"} ${what}${more ? "   " + more : ""}`); };
const refused = (r: Sent) => (r.ok ? "accepted" : `refused, code ${r.code}`);

const PRICE = 58.4668, standIn = Keypair.generate().publicKey;
const [owner] = PublicKey.findProgramAddressSync([Buffer.from("pool")], standIn);
const pool = new Pool({ target: usd(2_500), cap: usd(12_500), wait: 1000n, window: 1000n, maxGapBps: 10n, maxAge: 70n });
pool.key = { publicKey: owner } as Keypair;
const x = new Exchange(PRICE, usd(500), owner), { c } = x, m = x.market.publicKey, mine = pool.portfolio.publicKey;
check(!PublicKey.isOnCurve(owner.toBytes()), "the owner is a program address, nobody has its key");
pool.setUp(x);
const lp = Keypair.generate(), tokens = c.tokens(USDC, lp.publicKey, usd(2_500));
pool.deposit(tokens, lp, usd(2_500)); pool.open(); x.tick(PRICE);
check(pool.read().cash === usd(2_500), "engine and market maker accept it as owner");

const ann = x.join("ann", usd(400)), bob = x.join("bob", usd(250));
check(x.trade(ann, mine, true, 15).ok && x.trade(bob, mine, false, 5).ok, "two traders open against the pool");
x.catchUp(PRICE * 0.98); // the pool is short 10 SOL, so it has gained
let ticket = pool.request(pool.live, tokens);

// from here on no price ever comes again
c.wait(1001n);
check(why(() => pool.exit(ticket)) !== "accepted", "trades open and no price: no exit yet", why(() => pool.exit(ticket)));
check(!c.send([core.startWindDown(P.core, m)]).ok, "the market cannot be ended too early");
c.wait(8100n);
check(c.send([core.startWindDown(P.core, m)]).ok, "after 9,000 slots without a price anybody can end it");
for (const p of [ann.portfolio, bob.portfolio, mine]) {
  const r = c.send([x.refresh(p)]), q = c.send([core.clearPosition(P.core, m, p)]);
  check(q.ok, "anybody can close a position at the last price", `refresh ${refused(r)}, close ${refused(q)}`);
}
check(c.send([core.resolveMarket(P.core, m)]).ok, "the market is settled");
for (const p of [ann.portfolio, bob.portfolio, mine])
  for (const l of x.pf(p).legs) check(c.send([core.claimResolved(P.core, m, p, l.place)]).ok, "a gain is paid out", money(l.posPnl));
check(x.pf(mine).legs.length === 0, "the pool has no position left");
const gone = c.send([core.closeMarket(P.core, m, c.payer.publicKey)]);
console.log(`     deleting the market account: ${refused(gone)}, the account ${c.account(m)?.length ? "is still there" : "is gone"}`);

ticket = { ...ticket, ready: c.slot + pool.rules.wait }; // ask again
c.wait(pool.rules.wait);
const cash = pool.read().cash, before = c.balance(tokens), said = why(() => pool.exit(ticket));
check(said === "accepted" && c.balance(tokens) - before === cash && pool.read().cash === 0n, "the depositor gets every cent that is left", `${money(cash)} of ${money(usd(2_500))} put in (${said})`);
for (const t of [ann, bob]) {
  const free = x.pf(t.portfolio).capital;
  check(c.send([core.withdrawCollateral(x.d, t.portfolio, x.pf(t.portfolio), t.usdc, free)], [t.key]).ok, `${t.name} gets out too`, money(free));
}
console.log(bad ? `${bad} FAILED` : "all ok"); process.exit(bad ? 1 : 0);
