/-
  Pawl.Constants
  Immutable on-chain constants, account layout offsets, discriminators, and custom error codes
  for PAWL — Sovereign SOL-Backed Floor Reserve.

  "The part that only lets it go up." (Strictly referring to the redeemable SOL floor per token.)
-/
import LeanSVM.Types

namespace Pawl

/-! ### Instruction Discriminators (8-byte LE ASCII tags) -/

/-- `"PAWLINT1"` (LE) — One-time `Vault` PDA initialization (callable only by `INIT_AUTHORITY`). -/
abbrev DISC_INIT    : UInt64 := 0x31544e494c574150
/-- `"PAWLHRV1"` (LE) — Permissionless Meteora DAMM v2 SOL fee harvest (`90%` Vault / `10%` Builder). -/
abbrev DISC_HARVEST : UInt64 := 0x315652484c574150
/-- `"PAWLRDM1"` (LE) — Permissionless atomic `$PAWL` burn + pro-rata SOL floor redemption. -/
abbrev DISC_REDEEM  : UInt64 := 0x314d44524c574150

/-! ### Vault Account Layout (`112` bytes, PDA seed `["vault"]`) -/

/-- `"PAWLV001"` (LE) — Active initialized `Vault` magic header. -/
abbrev VAULT_MAGIC : UInt64 := 0x313030564c574150

abbrev offMagic             : UInt64 := 0    -- u64 (8B)
abbrev offTokenMint         : UInt64 := 8    -- Pubkey (32B)
abbrev offBackingMint       : UInt64 := 40   -- Pubkey (32B)
abbrev offBackingVault      : UInt64 := 72   -- Pubkey (32B)
abbrev offStayTaxBps        : UInt64 := 104  -- u16 (2B)
abbrev offBuilderHarvestBps : UInt64 := 106  -- u16 (2B)
abbrev offBump              : UInt64 := 108  -- u8  (1B)
abbrev offTokenDecimals     : UInt64 := 109  -- u8  (1B)
abbrev vaultDataSize        : UInt64 := 112  -- 14 × 8B

/-- Basis points denominator (`100%`). -/
abbrev BPS_DENOM            : UInt64 := 10000
/-- Maximum immutable `stay_tax_bps` allowed at `Init` (`10%`). -/
abbrev MAX_STAY_TAX_BPS     : UInt64 := 1000
/-- Immutable Meteora `Harvest` builder fee share (`10%` Builder / `90%` PAWL Vault). -/
abbrev BUILDER_HARVEST_BPS  : UInt64 := 1000

/-! ### SPL Token Classic Layout Offsets -/

abbrev SPL_MINT_SIZE               : UInt64 := 82
abbrev SPL_MINT_OFF_AUTH_OPT       : UInt64 := 0   -- u32 (0 = None)
abbrev SPL_MINT_OFF_SUPPLY         : UInt64 := 36  -- u64
abbrev SPL_MINT_OFF_DECIMALS       : UInt64 := 44  -- u8
abbrev SPL_MINT_OFF_IS_INIT        : UInt64 := 45  -- u8 (1 = true)
abbrev SPL_MINT_OFF_FREEZE_OPT     : UInt64 := 46  -- u32 (0 = None)

abbrev SPL_ACC_SIZE                : UInt64 := 165
abbrev SPL_ACC_OFF_MINT            : UInt64 := 0   -- Pubkey (32B)
abbrev SPL_ACC_OFF_OWNER           : UInt64 := 32  -- Pubkey (32B)
abbrev SPL_ACC_OFF_AMOUNT          : UInt64 := 64  -- u64
abbrev SPL_ACC_OFF_DELEGATE_OPT    : UInt64 := 72  -- u32 (0 = None)
abbrev SPL_ACC_OFF_STATE           : UInt64 := 108 -- u8  (1 = Initialized)
abbrev SPL_ACC_OFF_CLOSE_AUTH_OPT  : UInt64 := 129 -- u32 (0 = None)

/-! ### Pinned External Program IDs & Addresses (4 × LE `UInt64`) -/

/-- Wrapped SOL (`So11111111111111111111111111111111111111112`). -/
abbrev WSOL_MINT_W0 : UInt64 := 0x8481abfe57889b06
abbrev WSOL_MINT_W1 : UInt64 := 0x35c01846637f68fb
abbrev WSOL_MINT_W2 : UInt64 := 0x553beb1adc39c4da
abbrev WSOL_MINT_W3 : UInt64 := 0x0100000000f0a098

/-- Official Meteora DAMM v2 (`cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG`). -/
abbrev METEORA_DAMM_V2_W0 : UInt64 := 0x9c157a6535212d09
abbrev METEORA_DAMM_V2_W1 : UInt64 := 0x8edb706ab6d4872b
abbrev METEORA_DAMM_V2_W2 : UInt64 := 0x20af6af79f385297
abbrev METEORA_DAMM_V2_W3 : UInt64 := 0xed5af9383a06ed6c

/-- Anchor discriminator `sha256("global:claim_position_fee")[0..8]` (LE).
    This is the ONLY Meteora instruction discriminator anywhere in the PAWL binary. -/
abbrev METEORA_CLAIM_FEE_DISC : UInt64 := 0xd3a22185119a26b4

/-- One-time `Init` caller guard (`AYgBXgNEnrveaQwo4xn2spCf6cq1L5WZkJy9xSpbD82p`).
    Prevents frontrunning `Init` before presale launch; has ZERO privileges after `Init`. -/
abbrev INIT_AUTHORITY_W0 : UInt64 := 0x11d5ad7b787dd68d
abbrev INIT_AUTHORITY_W1 : UInt64 := 0xbbae993e4f15e808
abbrev INIT_AUTHORITY_W2 : UInt64 := 0x5ce6389e0ff1265e
abbrev INIT_AUTHORITY_W3 : UInt64 := 0x853c57b50b6618af

/-- Hardcoded `BUILDER_TREASURY` wSOL ATA (`F8dLMm7G16EZyVB81V5hC79MEo96G3Tf3iuY9UwaeSn2`)
    receiving `10%` of harvested Meteora SOL fees (owner: `5Y1ZH87dpxFQh6QBGrfkZRfPMxwzFfDoVctE2yBwj4LM`). -/
abbrev BUILDER_TREASURY_ATA_W0 : UInt64 := 0xce68df86edc3f7d1
abbrev BUILDER_TREASURY_ATA_W1 : UInt64 := 0x9b957b39809120ac
abbrev BUILDER_TREASURY_ATA_W2 : UInt64 := 0xee699b3d02376bad
abbrev BUILDER_TREASURY_ATA_W3 : UInt64 := 0x0ff17d31f64bdca7

/-! ### Custom Error Codes (`6000–6009`) -/

abbrev ERR_BAD_DATA       : UInt64 := 6000
abbrev ERR_BAD_PDA        : UInt64 := 6001
abbrev ERR_ALREADY_INIT   : UInt64 := 6002
abbrev ERR_BAD_VAULT      : UInt64 := 6003
abbrev ERR_MINT_NOT_FIXED : UInt64 := 6004
abbrev ERR_BAD_SPL_VAULT  : UInt64 := 6005
abbrev ERR_BAD_TAX        : UInt64 := 6006
abbrev ERR_ZERO_PAYOUT    : UInt64 := 6007
abbrev ERR_BAD_PROGRAM    : UInt64 := 6008
abbrev ERR_UNAUTHORIZED   : UInt64 := 6009

end Pawl
