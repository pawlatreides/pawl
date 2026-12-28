# Pawlcolator v0.3 spec

**Status: written and tested against the real engine. Not deployed, no outside review.** The program is in
[program](program). The model and its proofs are in [Spec.lean](Spec.lean). The [local test](sim/flow.ts) runs the flow on copies of the mainnet programs.

A SOL/USDC perp market on toly's deployed engine. Depositors fund a pool that always offers a price and earns the
spread. Trading fees buy PAWL and burn it. PAWL's program and vault are not touched.

Toly's own to-do list (percolator-lean #409) describes this pool as "a program of its own, no change of Core or
PropAMM", and names the hard part: the value of a share while trades are open.

## What is new

| Part | Who wrote it | New? |
|---|---|---|
| **Pool program**: 11 actions, 3 account types, no admin | us | **NEW**, on-chain |
| Set-up script, trading page, bots | us | **NEW**, off-chain |
| Margin, trades, liquidations (Core) | toly, on mainnet, frozen | reused |
| Quotes around the price (PropAMM) | toly, on mainnet, frozen | reused |
| SOL price from Pyth (oracle adapter) | toly, on mainnet, frozen | reused |
| Market's loss buffer (Insurance) | toly, on mainnet, frozen | reused |
| Fee auction (Reward), set to take PAWL | toly, on mainnet, frozen | reused, new config |
| PAWL mint and vault | PAWL, frozen | reused |

Reference version: percolator-lean `54c7ebe`, the one on mainnet. We make our own exchange record on it (`InitDex`),
so our USDC sits in its own vault, apart from toly's bounty money.

Left out on purpose: a coin, voting, emissions, fee splits, more than one market.

The new program's accounts: **Pool** (settings and totals), **Receipt** (one person's shares and exit request) and
**Join** (one waiting deposit).

## Money flow

```
depositors --USDC--> waiting account --> Core portfolio <--trades--> traders <--trades--> other market makers
                      (pool program)        |  spread stays with the pool
        <-------------- exits --------------+
all openings --trading fee--> Reward auction <--PAWL bids-- anybody
                                   |  USDC goes to bidders
                                   +--> PAWL burned
```

Waiting deposits never sit in the engine, so traders cannot win them.

## The six actions

| # | Action | Who | What it does |
|---|---|---|---|
| 1 | **SetUp** | anybody, once | Fixes all settings. Makes the Core portfolio and the PropAMM record, both owned by the pool's own address. |
| 2 | **Deposit** | anybody | Before opening: 1 USDC = 1 share, at once. After: the money waits, no shares yet. |
| 3 | **Open** | anybody, once | Only at exactly the target. Moves the USDC into Core and switches the market maker on. |
| 4 | **Settle** | anybody | After the wait: a waiting deposit gets shares at the price of that moment. |
| 5 | **RequestExit** | holder | Sets shares aside and starts the wait. They still carry gains and losses. |
| 6 | **Withdraw** | holder | Before opening: full refund. After: pays a ready exit, or returns a deposit that was not settled in time. |

**Share price.** In: `shares = amount x all shares / (cash + unpaid gains)`. Out: `cash x shares / all shares`.
So a newcomer pays for gains that are still unpaid, and a leaver does not receive them. Both favour those who stay.

**Both need** a refreshed portfolio, an engine price close to Pyth, both prices young, and a wait. A deposit also needs a live market and
room under the cap. The depositor names the fewest shares they accept. With no position left, an exit needs no price:
the pool is then only cash.

**No admin.** The program has no action that changes any setting, PropAMM's included. The upgrade key is burned before
the first public deposit.

## Other market makers

Core lets a trader pick any market maker that has a quote. The pool is one of them, with no special right. The trading
page should send each trade to the best price. This needs no new on-chain code.

## Minting or voting later

Receipts use the byte layout that toly's Incentives program reads for pool receipts (`PVLR`, target kind 0). A separate
project coin could then reward depositors without a change to the pool.

- The pool must move `startSlot` when shares are added, or new shares would earn for time they were not there.
- PAWL cannot be that coin: its mint authority is gone.
- Toly's note says kind 0 "changes to receipts of the pool above, or goes". The mainnet version has it and is frozen.
  A later version may not.
- Receipts cannot be traded.

## Proved in the model

1. Before opening, you can always leave with everything. A deposit that was not settled in time always comes back in
   full, whatever traders won.
2. Trading opens only at the target.
3. A newcomer never takes money from those who are in. Going in and straight out never makes money. A deposit never
   brings the pool above the cap.
4. A leaver never takes money from those who stay. After opening, no action of our program lowers the cash per share.
5. An exit is paid by its formula, never early, late or too far from the feed price.
6. With no open trades, everybody who waited can leave, with a live feed or a dead one (if the shares are worth at
   least one unit).
7. The last one out gets all the cash that is left.
8. Burning PAWL never lowers `backing / supply`, and raises it once the vault holds SOL.

**Not proved:** anything about accounts, signatures, token transfers or compiled code. The model lets the engine change
the pool's money in any way, so it says nothing about profit or loss.

## Assumptions

1. Toly's five deployed programs do what their promises say. We cannot patch them.
2. Pyth's SOL price is honest and keeps coming.
3. Somebody runs the bots: prices, refreshes, liquidations, settling deposits, auctions. Anybody can.
4. Somebody bids PAWL when USDC is on offer.
5. USDC keeps its value, and Circle does not freeze a vault.
6. Solana, SPL Token and the Lean-to-Solana compiler work as described.

## Local test, 28 Dec 2026

The five programs were downloaded from mainnet. SOL's price ($58.47) and the PAWL mint are real copies too. A script with
a plain key plays the pool program, by the rules of the model. So this tests the design and the engine. `npm run program`
tests the real program, with the same engine: 209 checks.

`cd sim && npm i && npm run flow`: 35 checks pass. What it showed:

- **A gap in this spec, now closed.** The engine takes a deposit at a day-old price. The pool must ask for a young one.
- Opening and closing with a new price costs a trader about 0.22%. The pool's own fee is covered by the spread.
- With all open trades on one side, $828 of $2,500 had to stay in the engine (the pool program keeps twice that). The rest could leave, and traders could still close.
- A 3% price move takes about 22 seconds to reach the engine, with a new price every 2 slots. Exits wait that long.
  Racing it lost money for the trader in all three tries.
- A 45% crash that nobody acted on took $70 of the $500 buffer, from one $731 trade. With no buffer the market closed for good.
- Fees were sold for PAWL and the PAWL was burned.
- A trade needs both portfolios refreshed in the same transaction. The page has to add that.

`npm run contain`: **the leverage limit can be passed** (percolator-lean #478, open). Anybody can add a market to an
exchange. With one of their own, a trader held 9.7x while our settings were 5x with 10% maintenance margin. The real limit is the
maintenance margin. So the settings are now 3x with 20%: 4.9x was still accepted, 5.03x and more was refused.

`npm run ending`: the feed dies for good with trades open. After 9,000 slots anybody can end the market and close the
positions. The depositor and both traders were paid in full.

Not tested: #484, #481, funding over days, several traders at once under load.

## New risks

| Risk | What limits it | Left over |
|---|---|---|
| **Wrong share price on the way in or out** (the main one) | wait, window, price check, two-sided pricing | A lagging engine price inside the allowed gap |
| **A bug in the pool program**, frozen for good | small program, proofs on the real code, cap, bounty | All pool money, up to the cap and later gains |
| **Traders win** | cap on open trades, spread | Depositors can lose everything |
| **Exits blocked by open trades** | low limit on open trades, partial exits | Up to the pool's margin, for as long as trades stay open |
| **Newcomer pays for gains never paid** | `atLeast` | A small overpayment |
| **Bots stop** | anybody can run them | Old prices block trades and exits until a price comes, or until anybody ends the market. Waiting deposits still come back. |
| **Leverage limit can be passed** (#478, reproduced) | maintenance margin, bots, buffer | Up to 5x in a 3x market |
| **Other open engine reports** (#484, #481) | our own market set-up, tests before launch | Not checked by us yet |
| **Settings are wrong** | simulate first, small cap | Only a new pool can change them |

From #484, for our set-up: no loose cash in the buffer before its first deposit, `minBatch` of at least 2, an even
`maxMoveBps`.

## Settings

| Setting | Value | State |
|---|---|---|
| Trading fee | 0.02%, all to the PAWL auction | approved |
| Half-spread | 0.10%, to the pool, plus 0.05% for each second of the price's age. No price older than 5 s | approved 28 Dec |
| Largest leverage | 3x | approved 28 Dec |
| Opening target | $2,500 | approved 28 Dec |
| Pool cap after opening | $12,500 | approved 28 Dec |
| Limit on open trades | about $2,500 per side, fixed at 42.75 SOL | approved 28 Dec |
| Deposit and exit wait | 24 hours (set in slots, whose length changes) | proposed |
| First buffer | $500 | proposed |
| Maintenance margin | 20%. It holds the bypass of #478 to 5x | approved 28 Dec |
| Window, price gap, price age, auction length and reserve price | open (test: 0.1% gap, 70 slots) | open |

The limit on open trades is fixed when the market is made. Later deposits make the pool safer, not the market bigger.

## Build order

1. ~~Local test against copies of the mainnet programs~~ (done, see above).
2. Simulate the settings on past SOL prices. Done for the spread, not for margins and limits.
3. ~~Write the pool program in `lean-svm`, with proofs about the real handlers~~ (done; what is not proved: [README](README.md)).
4. ~~Attack tests: price jumps around deposits and exits, blocked exits, dead feed, empty buffer~~ (done).
5. ~~`--certify`, 0 `sorry`, standard axioms only~~ (done; `read-bounds` is not certified).
6. Own money on mainnet, then a bounty, outside review and legal advice, then public deposits.
