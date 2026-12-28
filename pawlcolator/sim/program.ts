/** The pool program before and at opening: set-up, deposits, refunds, attacks. `npm run program` runs this and later.ts. */
import { Keypair, PublicKey, SystemProgram, type AccountMeta } from "@solana/web3.js";
import { P, PAWL, USDC, money, rec, usd } from "./chain.js";
import { TOKEN_PROGRAM } from "./vendor/percolator-next/wire.js";
import { ID, TARGET, RECEIPT, World, done, ix, must, no, ok, r, s, u64, w } from "./world.js";

console.log("-- set-up");
{
  const a = new World(), x = a.x, m = x.market.publicKey, some = Keypair.generate().publicKey.toBuffer();
  const fields: [string, number, Buffer][] = [["is winding down", 4, Buffer.from([1])], ["has another front limit", 6, Buffer.from([1, 0])], ["is of another exchange", 16, some],
    ["has 10x leverage", 208, u64(1000n)], ["has another maintenance margin", 216, u64(900n)], ["has another liquidation fee", 224, u64(51n)], ["has another trading fee", 232, u64(3n)],
    ["moves faster", 240, u64(7n)], ["has another smallest margin", 256, u64(1n)], ["may use older prices", 264, u64(9001n)], ["allows more open trades", 248, u64(42_750_001n)], ["has other funding", 272, u64(1n)]];
  for (const [what, at, bytes] of fields) no(`a market that ${what}`, a.bent(m, P.core, at, bytes, () => a.setUp()), 600);
  no("an exchange in another currency", a.bent(x.d.dex, P.core, 8, PAWL.toBuffer(), () => a.setUp()), 602);
  const pawl = a.c.tokens(PAWL, a.pool, 0n);
  no("everything in another currency", a.bent(x.d.dex, P.core, 8, PAWL.toBuffer(), () => a.setUp({ mint: PAWL, money: pawl })), 602);
  no("a money account in another currency", a.setUp({ money: pawl }), 602);
  no("a money account of somebody else", a.setUp({ money: a.c.tokens(USDC, a.c.payer.publicKey, 0n) }), 602);
  no("a money account that already holds money", a.setUp({ money: a.c.tokens(USDC, a.pool, 5n) }), 602);
  no("a money account of another token program", a.setUp({ money: a.forged(a.moneyAt, P.core, 0, Buffer.alloc(0)) }), 602);
  no("a money account that somebody else may spend from", a.setUp({ money: a.forged(a.moneyAt, TOKEN_PROGRAM, 72, Buffer.from([1])) }), 602);
  no("a frozen money account", a.setUp({ money: a.forged(a.moneyAt, TOKEN_PROGRAM, 108, Buffer.from([2])) }), 602);
  no("a money account that somebody else may close", a.setUp({ money: a.forged(a.moneyAt, TOKEN_PROGRAM, 129, Buffer.from([1])) }), 602);
  no("another program as the engine", a.setUp({ core: P.propamm }), "IllegalOwner");
  // a false engine that owns a false market and a false exchange
  const [md, dd] = [a.c.account(m)!, a.c.account(x.d.dex)!];
  a.c.put(m, md, P.propamm); a.c.put(x.d.dex, dd, P.propamm);
  no("a false engine with its own market", a.c.send([ix(0, [w(a.pool), s(w(a.c.payer.publicKey)), r(m), r(x.d.dex), r(a.moneyAt), r(USDC), r(P.propamm), r(SystemProgram.programId)])]), 608);
  a.c.put(m, md, P.core); a.c.put(x.d.dex, dd, P.core);
  no("a portfolio on another exchange", a.setUp({ dex4: a.forged(x.d.dex, P.core, 0, Buffer.alloc(0)) }), 607);
  no("a portfolio for another market", a.setUp({ mkt4: a.forged(m, P.core, 0, Buffer.alloc(0)) }), 607);
  const fees: [string, PublicKey, number, Buffer][] = [["is not from the auction program", P.core, 0, Buffer.alloc(0)], ["is for another market", P.reward, 72, some], ["is for an older market at this address", P.reward, 320, u64(77n)], ["burns another coin", P.reward, 168, USDC.toBuffer()]];
  for (const [what, owner, at, bytes] of fees) no(`an auction that ${what}`, a.setUp({ auction: a.forged(x.k.config, owner, at, bytes) }), 617);
  const { insurance, buffer } = x.pools, keyed: [string, PublicKey, number, Buffer][] = [["is not from the insurance program", P.core, 0, Buffer.alloc(0)], ["is of another market", P.insurance, 88, some], ["is of an older market", P.insurance, 160, u64(77n)]];
  for (const [what, owner, at, bytes] of keyed) no(`a buffer that ${what}`, a.setUp({ buffer: a.forged(buffer.pool, owner, at, bytes) }), 618);
  no("insurance and buffer mixed up", a.setUp({ insurance: buffer.pool, buffer: insurance.pool }), 618);
  no("prices for another market", a.setUp({ mkt5: a.forged(m, P.core, 0, Buffer.alloc(0)) }), 607);
  const o = x.oracle.publicKey, adapters: [string, PublicKey, number, Buffer][] = [["is not from the oracle program", P.core, 0, Buffer.alloc(0)], ["serves another engine", P.oracle, 8, some],
    ["serves another market", P.oracle, 40, some], ["reads another feed", P.oracle, 72, some], ["serves an older market at this address", P.oracle, 456, u64(77n)],
    ["reads another kind of feed", P.oracle, 5, Buffer.from([2])], ["mixes in a second feed", P.oracle, 7, Buffer.from([3])], ["reads another coin", P.oracle, 152, some],
    ["takes older prices", P.oracle, 104, u64(61n)], ["takes vaguer prices", P.oracle, 112, u64(101n)], ["gives an average", P.oracle, 280, u64(1n)]];
  for (const [what, owner, at, bytes] of adapters) no(`a price adapter that ${what}`, a.setUp({ adapter: a.forged(o, owner, at, bytes) }), 601);
}
for (const [what, steps] of [["prices", [0, 1]], ["a portfolio", [0, 2]]] as [string, number[]][]) {
  const h = new World(); must(`a stranger sets a pool up without ${what}`, h.setUp({}, steps)); no("then nobody can deposit, so nobody can open it", h.deposit(h.person(usd(2.5)), usd(2.5)), 603);
}
const a = new World();
must("the pool, its portfolio and its prices", a.setUp());
{
  const first = a.c.account(a.pool)!, [portfolio, quote] = [a.portfolio, a.quote];
  a.portfolio = Keypair.generate(); a.quote = Keypair.generate();
  no("a second set-up", a.setUp(), "AccountAlreadyInitialized");
  const step = (op: number, keys: AccountMeta[], made: Keypair, size: number, by: PublicKey) => a.c.send([a.c.empty(made.publicKey, size, by), ix(op, keys)], [made]);
  no("a second portfolio", step(4, [w(a.pool), r(a.x.d.dex), s(w(a.portfolio.publicKey)), r(P.core), r(a.x.market.publicKey), r(a.x.k.config), r(a.x.pools.insurance.pool), r(a.x.pools.buffer.pool)], a.portfolio, rec.PORTFOLIO_SIZE, P.core), 603);
  no("other prices", step(5, [w(a.pool), r(a.x.market.publicKey), s(w(a.quote.publicKey)), r(a.x.oracle.publicKey), r(P.propamm)], a.quote, rec.PROP_AMM_SIZE, P.propamm), 603);
  [a.portfolio, a.quote] = [portfolio, quote];
  ok("the pool is unchanged", a.c.account(a.pool)!.equals(first));
}
ok("the pool's address owns the portfolio", a.x.pf(a.portfolio.publicKey).owner.equals(a.pool));

console.log("-- before opening");
const ann = a.person(usd(2_250)), bob = a.person(usd(750)), eve = a.person(usd(25));
{
  // made in an earlier transaction, so its signature is not there any more
  const late = a.person(usd(2.5));
  a.c.must("receipt", [a.c.empty(late.receipt.publicKey, RECEIPT, ID)], [late.receipt]); late.fresh = false;
  no("a new receipt that does not sign", a.deposit(late, usd(1)), "MissingRequiredSignature");
}
no("a deposit of nothing", a.deposit(ann, 0n), 606);
must("ann deposits $2,000", a.deposit(ann, usd(2_000)));
no("bob would go over the target", a.deposit(bob, usd(500.25)), 604);
must("bob deposits $375", a.deposit(bob, usd(375)));
no("open too early", a.open(), 604);
no("a deposit in another currency", a.deposit(ann, usd(1), { mint: PAWL }), 602);
{
  const R = ann.receipt.publicKey, some = Keypair.generate().publicKey.toBuffer(), blank = Keypair.generate();
  no("a deposit on a receipt of another pool", a.bent(R, ID, 8, some, () => a.deposit(ann, usd(1))), 605);
  no("a deposit on something that is not a receipt", a.bent(R, ID, 0, Buffer.from("PWLP"), () => a.deposit(ann, usd(1))), 605);
  no("a refund on a receipt of another pool", a.bent(R, ID, 8, some, () => a.refund(ann, usd(1))), 605);
no("a refund of nothing", a.refund(ann, 0n), 606);
no("more than the pool has", a.bent(a.pool, ID, 8, u64(0n), () => a.refund(ann, 1n)), 606);
  no("a refund in another currency", a.refund(ann, usd(1), { mint: PAWL }), 602);
  no("a refund from another account of the pool", a.refund(ann, usd(1), { money: a.c.tokens(USDC, a.pool, usd(1.25)) }), 607);
  // an unused receipt that already counts shares
  const d = Buffer.alloc(RECEIPT); d.writeBigUInt64LE(usd(1_250), 72); a.c.put(blank.publicKey, d, ID);
  no("a new receipt that already has shares", a.c.send([ix(1, [w(a.pool), s(w(blank.publicKey)), s(r(ann.key.publicKey)), w(ann.tokens), r(USDC), w(a.moneyAt), r(TOKEN_PROGRAM)], u64(1n))], [ann.key, blank]), 605);
}
no("money sent to another account", a.deposit(ann, usd(1), { money: eve.tokens }), 607);
no("eve deposits on ann's receipt", a.deposit({ ...eve, receipt: ann.receipt, fresh: false }, usd(1)), 605);
no("eve takes ann's money with her own key", a.refund({ ...eve, receipt: ann.receipt }, usd(1)), 605);
no("eve names ann as the owner but cannot sign", a.refund({ ...ann, tokens: eve.tokens }, usd(1), {}, null), "MissingRequiredSignature");
no("ann takes more than she has", a.refund(ann, usd(2000.25)), 606);
must("ann takes $250 back", a.refund(ann, usd(250)));
ok("she has it", a.c.balance(ann.tokens) === usd(500) && a.shares(ann) === usd(1_750));
ok("the pool holds exactly what the receipts say", a.c.balance(a.moneyAt) === a.read().live && a.read().live === usd(2_125));
must("bob adds $375, now it is exactly the target", a.deposit(bob, usd(375)));

console.log("-- opening");
no("with another portfolio", a.open({ portfolio: a.x.join("eve", usd(1)).portfolio }), 607);
no("with another exchange", a.open({ dex: a.forged(a.x.d.dex, P.core, 0, Buffer.alloc(0)) }), 607);
no("with other money of the pool", a.open({ money: a.c.tokens(USDC, a.pool, TARGET) }), 607);
no("with other prices", a.open({ quote: a.forged(a.quote.publicKey, P.propamm, 0, Buffer.alloc(0)) }), 607);
no("with another token program", a.open({ token: SystemProgram.programId }), 608);
no("with another market", a.open({ mkt: a.forged(a.x.market.publicKey, P.core, 0, Buffer.alloc(0)) }), 607);
no("in a market that winds down", a.bent(a.x.market.publicKey, P.core, 4, Buffer.from([1]), () => a.open()), 600);
no("in a market without a young price", a.bent(a.x.market.publicKey, P.core, 288, u64(a.c.slot - 71n), () => a.open()), 613);
must("anybody opens", a.open());
const pf = a.x.pf(a.portfolio.publicKey);
ok("all the money is in the engine", pf.capital === TARGET && a.c.balance(a.moneyAt) === 0n && a.read().isOpen === 1, money(pf.capital));
no("open twice", a.open(), 603);
no("a deposit after opening (that is what Join is for)", a.deposit(ann, usd(1)), 603);
no("a refund after opening", a.refund(ann, usd(1)), 603);

console.log("-- a real trade against the pool");
a.x.context = a.quote;
const tom = a.x.join("tom", usd(250));
must("tom buys 10 SOL from the pool", a.x.trade(tom, a.portfolio.publicKey, true, 10));
ok("the pool is short 10 SOL", a.x.pf(a.portfolio.publicKey).legs.length === 1);
done();
