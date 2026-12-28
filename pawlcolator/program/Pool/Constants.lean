import LeanSVM.Verify.Memory
import Percolator.Layout

/-! Every setting and every fixed address. Nothing here can change after deployment.
"proposed" marks a number that the owner has not confirmed. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM.Verify (Pubkey)

/-! ### The pool -/
def TARGET : UInt64 := 2_500_000_000 -- approved 28 Dec: $2,500. Trading opens at exactly this much

def CAP : UInt64 := 12_500_000_000    -- approved 28 Dec: $12,500. No later deposit brings the pool above it
/-! A slot takes about 0.216 seconds today. If that changes, so do these times. -/
def WAIT : UInt64 := 400_000          -- proposed: about 24 hours, for deposits and exits after opening
def WINDOW : UInt64 := 100_000        -- proposed: about 6 hours in which a ready request can be used
def MAX_AGE : UInt64 := 70            -- proposed: about 15 seconds. Older prices do not price shares
def MAX_PRICE_AGE : UInt64 := 15      -- proposed: seconds since Pyth published the price that shares are priced at
def CUSHION : UInt64 := 2             -- proposed: an exit leaves twice the money that the open trades need
def MAX_FEED_AGE : UInt64 := 60       -- seconds, for the engine's own price
def MAX_FEED_CONF_BPS : UInt64 := 100
def MAX_GAP_BPS : UInt64 := 10        -- proposed: 0.1%, engine against Pyth

/-! ### What the market must look like, or `SetUp` refuses it -/
def IM_BPS : UInt64 := 3333            -- approved 28 Dec: 3x
def MM_BPS : UInt64 := 2000            -- approved 28 Dec: 20%. It also holds the bypass of percolator-lean#478 to 5x
def LIQ_FEE_BPS : UInt64 := 50         -- proposed
def TRADE_FEE_BPS : UInt64 := 2        -- approved: 0.02%
def MAX_MOVE_BPS : UInt64 := 6         -- proposed
def MIN_MM : UInt64 := 1_000_000       -- proposed
def MAX_STALENESS : UInt64 := 9000     -- proposed
def MAX_FRONT_BPS : UInt16 := 5000     -- proposed

def MAX_OI : UInt64 := 42_750_000       -- approved 28 Dec: at most 42.75 SOL of open trades on each side, about $2,500
def FUNDING : UInt64 := 5066549602266644480  -- proposed: at most 0.05% in eight hours; a premium fades in 18,000 slots

/-! ### The price at which the pool trades -/
def HALF_SPREAD_BPS : UInt64 := 10     -- approved 28 Dec: 0.10%
def MAX_FILL : UInt64 := 1_000_000_000 -- proposed
def QUOTE_AGE : UInt64 := 5            -- approved 28 Dec: seconds
def QUOTE_CONF_BPS : UInt64 := 50      -- proposed
def STALE_CENTI_BPS : UInt64 := 500    -- approved 28 Dec: +0.05% for each second of the price's age

/-! ### Fixed addresses -/
def CORE : Pubkey := ⟨0x1973044685d05849, 0x1bb3e5d4874d0bcf, 0x60350a93b7294fa6, 0x9aeb07a80726cce⟩
def PROPAMM : Pubkey := ⟨0x797835336fd61e34, 0x1d805cd566abce92, 0x14ed91f0f610b36c, 0xd0339a6626c8d020⟩
def ORACLE : Pubkey := ⟨0xfe841a3f26f7e37b, 0x16572d2b019a881, 0x69856cc1ba834a55, 0x305d9208102fb285⟩
def USDC : Pubkey := ⟨0x3aaddbbef37afac6, 0x3174c9ab6af3653d, 0xe4e0f6d2c2e4bbb1, 0x615d2f450302a67c⟩
def REWARD : Pubkey := ⟨0xf4575c53fb308983, 0xed1832a8a0b9eeb8, 0x75fb53d13d552418, 0x7bb311e3262ae4f5⟩
def INSURANCE : Pubkey := ⟨0xee657580849b1ce8, 0x8cc7b310d6c96496, 0x86c93d0878389126, 0x187f69f9cb568e44⟩
def PAWL : Pubkey := ⟨0xfe0e55fb0e4dc64c, 0x5091284bb63d87e9, 0xa0e3d8c4df868161, 0x6d2a98950300ed03⟩
def CLOCK : Pubkey := ⟨0xc974c71817d5a706, 0xb65e1d6998635628, 0x5c6d4b9ba3b85e8b, 0x215b5573⟩
/-- The name of SOL/USD at Pyth. -/
def FEED_ID : Pubkey := ⟨0xa4eb2cda6f8b0def, 0x39dad195405da11d, 0xbcc7c6d08e2f0d2a, 0x6db580c2c8fa4c0f⟩
/-- Pyth's SOL/USD account. -/
def FEED : Pubkey := ⟨0xdfed0d3404473160, 0x248f147224d41f37, 0xacb25e1a6d1a9d8e, 0x43b2d6d57f8bcd3a⟩

/-- First seed of a pool's address: "pwlp". The second is the market, so a market has one pool. -/
def TAG_POOL : UInt32 := 0x706C7770

namespace E
def market : UInt64 := 600     -- not a market with our terms, or already in use
def price : UInt64 := 601      -- the adapter is not this market's Pyth adapter
def money : UInt64 := 602      -- not an empty USDC account of the pool
def isOpen : UInt64 := 603     -- trading is open: this action is for before
def target : UInt64 := 604     -- over the target, or the target is not reached
def receipt : UInt64 := 605    -- not this owner's receipt of this pool
def amount : UInt64 := 606     -- zero, or more than there is
def account : UInt64 := 607    -- another account than the one the pool stores
def program : UInt64 := 608    -- another program than the fixed one
def aliased : UInt64 := 609    -- the same account twice
def fees : UInt64 := 617       -- the trading fees do not go to an auction for PAWL
def buffers : UInt64 := 618    -- somebody may hold a key to the insurance or the buffer
def cushion : UInt64 := 619    -- the open trades would have too little money behind them
def early : UInt64 := 611      -- the wait is not over
def late : UInt64 := 612       -- the window is over, or for `TakeBack`: not over yet
def stale : UInt64 := 613      -- a price that is too old, or a portfolio that needs a refresh
def gap : UInt64 := 614        -- the engine's price is too far from Pyth's
def cap : UInt64 := 615        -- over the cap
def least : UInt64 := 616      -- less than the caller accepts
def opcode : UInt64 := 610     -- no such action
end E
end Pawlcolator
