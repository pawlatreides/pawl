/**
 * Can settings alone contain percolator-lean #478? `IM=3333 MM=2000 npx tsx contain.ts`. Each size is tried from the same state.
 * The trick of #478 against our settings: does a stranger's own market on our exchange lift the leverage limit of our
 * SOL market? `npm run contain`. Local copy only.
 */
import { Keypair } from "@solana/web3.js";
import { Exchange, P, TERMS, USDC, core, money, rec, usd, type Sent, type Trader } from "./chain.js";
import { call, signs, read, write, u8, u64 } from "./vendor/percolator-next/wire.js";
import { Pool } from "./pool.js";

const IM = BigInt(process.env.IM ?? 3333), MM = BigInt(process.env.MM ?? 2000);
Object.assign(TERMS, { imBps: IM, mmBps: MM });
const PRICE = 58.4668;
const pool = new Pool({ target: usd(10_000), cap: usd(50_000), wait: 1n, window: 9n, maxGapBps: 10n, maxAge: 70n });
const x = new Exchange(PRICE, usd(500), pool.key.publicKey, TERMS, 10_000), { c, d } = x;
pool.setUp(x);
const lp = Keypair.generate(), lpT = c.tokens(USDC, lp.publicKey, usd(10_000));
pool.deposit(lpT, lp, usd(10_000)); pool.open(); x.tick(PRICE);
const maker = pool.portfolio.publicKey, show = (r: Sent) => (r.ok ? "accepted" : `refused, code ${r.code}`);

// the stranger's own market, with a price of their own
const own = Keypair.generate(), boss = Keypair.generate(), who = boss.publicKey;
c.must("own market", [c.empty(own.publicKey, rec.MARKET_SIZE, P.core), core.createMarket(d, own.publicKey, who, {
  ...TERMS, imBps: 1000n, mmBps: 600n, maxMoveBps: 100n, liqFeeBps: 0n, tradeFeeBps: 0n, fundingCfg: 0n, maxOi: 10n ** 13n,
  maxFrontBps: 10_000n, rewardRecipient: who, insuranceAuth: who, bufferAuth: who, rentTo: who })], [own]);
let mark = usd(1);
const price = (p: bigint) => {
  mark = p;
  c.must("own price", [call(P.core, [write(own.publicKey), signs(read(who))], u8(4), u64(p))], [boss]);
};
c.wait(2n); price(mark);
const id = rec.readMarket(c.account(own.publicKey)!).marketId;
const eve = x.join("eve", usd(1500)), fay = x.join("fay", usd(3000)), gus = x.join("gus", usd(3000));
const swap = (b: Trader, s: Trader, qty: bigint) => c.must("own trade", [x.refresh(b.portfolio), x.refresh(s.portfolio),
  core.trade(d, { buyerKey: b.portfolio, buyer: x.pf(b.portfolio), sellerKey: s.portfolio, seller: x.pf(s.portfolio),
    orders: [{ market: own.publicKey, marketId: id, qty, price: 0n }] })], [b.key, s.key]);
swap(eve, fay, 10_000_000_000n);
for (let i = 0; i < 10; i++) { c.wait(2n); price(mark + mark / 100n); }
swap(gus, eve, 10_000_000_000n); // eve is out, fay has not paid yet
c.must("refresh", [x.refresh(eve.portfolio)]);
c.must("take money out", [x.refresh(eve.portfolio),
  core.withdrawCollateral(d, eve.portfolio, x.pf(eve.portfolio), eve.usdc, usd(500))], [eve.key]);
const own$ = () => { const p = x.pf(eve.portfolio); return p.capital + p.totalLockedMm; };
const unpaid = x.pf(eve.portfolio).legs.reduce((s, l) => s + l.posPnl, 0n);
console.log(`eve has ${money(own$())} of money and ${money(unpaid)} of unpaid gains in a market of her own`);

const buy = (sol: number, loan: bigint) => {
  c.wait(2n); c.pyth(PRICE); price(mark);
  const bank = c.tokens(USDC, who, loan);
  const note = call(P.propamm, [write(x.context.publicKey), read(x.oracle.publicKey)], u8(3), u8(0));
  const ready = [...x.crankSteps(), x.refresh(eve.portfolio), x.refresh(maker), note], trade = x.tradeStep(eve, maker, true, sol);
  if (loan === 0n) return c.send([...ready, trade], [eve.key]);
  return c.send([...ready, core.depositInsurance(d, own.publicKey, who, bank, loan), trade,
    core.withdrawInsurance(d, own.publicKey, who, bank, loan)], [eve.key, boss]);
};
// one size for each run of this file, so an accepted trade cannot change the next one
const sol = Number(process.env.SOL ?? 80), times = (sol * PRICE) / (Number(own$()) / 1e6);
for (const [name, loan] of [["honest", 0n], ["trick ", usd(3000)]] as const) {
  const r = buy(sol, loan);
  console.log(`${name} ${times.toFixed(2)}x  opening ${(1e4 / Number(IM)).toFixed(2)}x, maintenance ${(1e4 / Number(MM)).toFixed(2)}x: ${show(r)}`);
  if (r.ok) break;
}
