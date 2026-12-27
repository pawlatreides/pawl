/-
  Pawl.Vault
  Minimal, immutable, zero-admin Lean 4 → sBPF v3 Solana program for PAWL
  (Sovereign SOL-Backed Floor Reserve).

  Instructions (3 total — zero admin withdraw, zero pause, zero MintTo, zero remove_liquidity):
    1. `Init`    (`DISC_INIT`)    — One-time initialization of the canonical `["vault"]` PDA.
                                    Guarded by `INIT_AUTHORITY` against frontrunning; once
                                    initialized, `INIT_AUTHORITY` has zero privileges forever.
                                    Enforces classic SPL Token mint with `mint_authority == None`
                                    and `freeze_authority == None`, and wSOL backing vault with
                                    `delegate == None` and `close_authority == None`.
    2. `Harvest` (`DISC_HARVEST`) — Permissionless Meteora DAMM v2 `claim_position_fee` CPI
                                    signed by `["vault"]` PDA. Splits exact `claimed = after - before`:
                                    `10%` to hardcoded `BUILDER_TREASURY_ATA`, `90%` stays permanently
                                    in the PAWL Backing Vault.
    3. `Redeem`  (`DISC_REDEEM`)  — Permissionless atomic SPL `Burn(burn_amount)` + pro-rata wSOL
                                    `Transfer(payout)` where `stay_tax_bps` stays permanently in the
                                    backing vault, monotonically ratcheting the redeemable SOL floor.
-/
import LeanSVM
import Pawl.Constants
import Pawl.Math

open LeanSVM
open LeanSVM.Math
open LeanSVM.CPI

namespace Pawl

/-! ### Pinned Pubkey Checkers -/

@[inline] private def checkPubkeyWords (acc : AccountView) (w0 w1 w2 w3 : UInt64) (err : UInt64) :
    SolanaM Unit := do
  let k := AccountView.keyPtr acc
  let a0 ← loadU64 k 0
  let a1 ← loadU64 k 8
  let a2 ← loadU64 k 16
  let a3 ← loadU64 k 24
  SolanaM.require (a0 == w0 && a1 == w1 && a2 == w2 && a3 == w3) err

@[noinline] private def checkWsolMint (acc : AccountView) : SolanaM Unit :=
  checkPubkeyWords acc WSOL_MINT_W0 WSOL_MINT_W1 WSOL_MINT_W2 WSOL_MINT_W3 ERR_BAD_SPL_VAULT

@[noinline] private def checkMeteoraProg (acc : AccountView) : SolanaM Unit :=
  checkPubkeyWords acc METEORA_DAMM_V2_W0 METEORA_DAMM_V2_W1 METEORA_DAMM_V2_W2 METEORA_DAMM_V2_W3 ERR_BAD_PROGRAM

@[noinline] private def checkInitAuthority (acc : AccountView) : SolanaM Unit :=
  checkPubkeyWords acc INIT_AUTHORITY_W0 INIT_AUTHORITY_W1 INIT_AUTHORITY_W2 INIT_AUTHORITY_W3 ERR_UNAUTHORIZED

@[noinline] private def checkBuilderTreasuryAta (acc : AccountView) : SolanaM Unit :=
  checkPubkeyWords acc BUILDER_TREASURY_ATA_W0 BUILDER_TREASURY_ATA_W1 BUILDER_TREASURY_ATA_W2 BUILDER_TREASURY_ATA_W3 ERR_UNAUTHORIZED

@[noinline] private def checkVaultActive (vault : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) progId) ERR_BAD_VAULT
  SolanaM.require ((← AccountView.dataLen vault) == vaultDataSize) ERR_BAD_VAULT
  SolanaM.require ((← AccountView.readDataU64 vault offMagic) == VAULT_MAGIC) ERR_BAD_VAULT

/-! ### PDA Signer Helpers for Canonical `["vault", [bump]]` -/

/-- Write `["vault"(5B), bump(1B)]` `SolSignerSeedsC` into a 56-byte stack buffer `sbuf`
    (`seedBytes:8 + seedsArr:32 + signersArr:16`) and return `signersArr`. -/
@[inline] private def writeVaultSigner (sbuf : Ptr) (bump : UInt8) : SolanaM Ptr := do
  -- "vaul" = 0x6c756176 LE, 't' = 0x74
  storeU32 sbuf 0 0x6c756176
  storeU8  sbuf 4 0x74
  storeU8  sbuf 5 bump
  writePdaSignerSeeds2 (sbuf + 8) sbuf 5 (sbuf + 5) 1

/-- Verify `vault` equals the canonical PDA `tryFindProgramAddress(["vault"], progId)` and return `bump`. -/
@[noinline] private def verifyVaultPda (vault : AccountView) (progId : Ptr) : SolanaM UInt8 := do
  -- 8B seed + 16B seedsArr + 32B derivedKey + 8B bumpOut = 64 bytes
  let buf ← stackAlloc 64
  let seedsArr := buf + 8
  let outKey   := buf + 24
  let outBump  := buf + 56
  storeU32 buf 0 0x6c756176
  storeU8  buf 4 0x74
  storeU64 seedsArr 0 buf
  storeU64 seedsArr 8 5
  let rc ← tryFindProgramAddress seedsArr 1 progId outKey outBump
  SolanaM.require (rc == 0) ERR_BAD_PDA
  SolanaM.require (← pubkeyEq (AccountView.keyPtr vault) outKey) ERR_BAD_PDA
  loadU8 outBump 0

/-- SystemProgram `Allocate(112)` signed by `["vault", [bump]]`. -/
@[noinline] private def systemAllocateVault (sysProg vault : AccountView) (bump : UInt8) :
    SolanaM Unit := do
  -- 40B ix + 16B meta + 56B info + 16B data + 56B seeds = 184 bytes
  let buf ← stackAlloc 184
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 128
  storeU32 data 0 8
  storeU64 data 4 vaultDataSize
  writeMeta metas vault 1 1
  writeAccountInfo infos vault
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 12
  let signersArr ← writeVaultSigner sbuf bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- SystemProgram `Assign(progId)` signed by `["vault", [bump]]`. -/
@[noinline] private def systemAssignVault (sysProg vault : AccountView) (progId : Ptr) (bump : UInt8) :
    SolanaM Unit := do
  -- 40B ix + 16B meta + 56B info + 40B data + 56B seeds = 208 bytes
  let buf ← stackAlloc 208
  let metas := buf + 40
  let infos := buf + 56
  let data  := buf + 112
  let sbuf  := buf + 152
  storeU32 data 0 1
  pubkeyCopy (data + 4) progId
  writeMeta metas vault 1 1
  writeAccountInfo infos vault
  writeInstruction buf (AccountView.keyPtr sysProg) metas 1 data 36
  let signersArr ← writeVaultSigner sbuf bump
  let rc ← sysInvokeSignedC buf infos 1 signersArr 1
  SolanaM.require (rc == 0) rc

/-- Classic SPL Token `Transfer` (opcode 3) signed by `["vault", [bump]]` (5 args = `r1..r5`). -/
@[noinline] private def tokenTransferVaultSigned (tokProg source dest vault : AccountView)
    (amount : UInt64) : SolanaM Unit := do
  let bump ← AccountView.readDataU8 vault offBump
  -- 40B ix + 48B metas (3×16) + 168B infos (3×56) + 16B data + 56B seeds = 328 bytes
  let buf ← stackAlloc 328
  let metas := buf + 40
  let infos := buf + 88
  let data  := buf + 256
  let sbuf  := buf + 272
  storeU8  data 0 3
  storeU64 data 1 amount
  writeMeta metas        source 1 0
  writeMeta (metas + 16) dest   1 0
  writeMeta (metas + 32) vault  0 1
  writeAccountInfo infos         source
  writeAccountInfo (infos + 56)  dest
  writeAccountInfo (infos + 112) vault
  writeInstruction buf (AccountView.keyPtr tokProg) metas 3 data 9
  let signersArr ← writeVaultSigner sbuf bump
  let rc ← sysInvokeSignedC buf infos 3 signersArr 1
  SolanaM.require (rc == 0) rc

/-! ### Instruction 0 — `Init` (`DISC_INIT`) -/

/-- Accounts (6):
      0. `payer`         (S, W) — MUST equal `INIT_AUTHORITY` (one-time anti-frontrun guard)
      1. `vault`         (W)    — Canonical PDA `["vault"]` (uninitialized)
      2. `token_mint`    (R)    — Classic SPL Mint (`mint_authority == None`, `freeze_authority == None`)
      3. `backing_mint`  (R)    — `WSOL_MINT`
      4. `backing_vault` (R)    — Classic SPL wSOL Account owned by `vault` PDA (`delegate == None`, `close_auth == None`)
      5. `system_prog`   (R)    — Canonical System Program
    Data (18 bytes): `disc:u64 || stay_tax_bps:u16 || rent_lamports:u64` -/
@[noinline] private def handleInit (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 18) ERR_BAD_DATA
  let payer        := a0
  let vault        ← AccountView.nextCursor payer
  let tokenMint    ← AccountView.nextCursor vault
  let backingMint  ← AccountView.nextCursor tokenMint
  let backingVault ← AccountView.nextCursor backingMint
  let sysProg      ← AccountView.nextCursor backingVault

  SolanaM.require (← AccountView.isSigner payer) ERR_UNAUTHORIZED
  checkInitAuthority payer
  checkSystemProg sysProg
  SolanaM.require (← AccountView.isWritable vault) ERR_BAD_VAULT
  SolanaM.require ((← AccountView.dataLen vault) == 0) ERR_ALREADY_INIT
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr vault) (AccountView.keyPtr sysProg)) ERR_ALREADY_INIT

  let stayTaxBps   ← loadU16 ixPtr 8
  let rentLamports ← loadU64 ixPtr 10
  SolanaM.require (stayTaxBps.toUInt64 <= MAX_STAY_TAX_BPS) ERR_BAD_TAX

  let bump ← verifyVaultPda vault progId

  -- Verify `token_mint` is an initialized classic SPL Token Mint with ZERO mint & freeze authority
  let tokOwner := AccountView.ownerPtr tokenMint
  let tm0 ← loadU64 tokOwner 0
  let tm1 ← loadU64 tokOwner 8
  let tm2 ← loadU64 tokOwner 16
  let tm3 ← loadU64 tokOwner 24
  SolanaM.require (tm0 == TOKEN_PROG_W0 && tm1 == TOKEN_PROG_W1 &&
                   tm2 == TOKEN_PROG_W2 && tm3 == TOKEN_PROG_W3) ERR_MINT_NOT_FIXED
  SolanaM.require ((← AccountView.dataLen tokenMint) == SPL_MINT_SIZE) ERR_MINT_NOT_FIXED
  let mintData := AccountView.dataPtr tokenMint
  let mintAuthOpt   ← loadU32 mintData SPL_MINT_OFF_AUTH_OPT
  let mintIsInit    ← loadU8  mintData SPL_MINT_OFF_IS_INIT
  let freezeAuthOpt ← loadU32 mintData SPL_MINT_OFF_FREEZE_OPT
  let tokenDecimals ← loadU8  mintData SPL_MINT_OFF_DECIMALS
  SolanaM.require (mintAuthOpt == 0) ERR_MINT_NOT_FIXED
  SolanaM.require (mintIsInit == 1) ERR_MINT_NOT_FIXED
  SolanaM.require (freezeAuthOpt == 0) ERR_MINT_NOT_FIXED

  -- Verify `backing_mint` is wSOL
  checkWsolMint backingMint

  -- Verify `backing_vault` is an initialized classic SPL Token wSOL account owned by `vault` PDA
  -- with NO delegate and NO close authority
  let bvOwner := AccountView.ownerPtr backingVault
  let bv0 ← loadU64 bvOwner 0
  let bv1 ← loadU64 bvOwner 8
  let bv2 ← loadU64 bvOwner 16
  let bv3 ← loadU64 bvOwner 24
  SolanaM.require (bv0 == TOKEN_PROG_W0 && bv1 == TOKEN_PROG_W1 &&
                   bv2 == TOKEN_PROG_W2 && bv3 == TOKEN_PROG_W3) ERR_BAD_SPL_VAULT
  SolanaM.require ((← AccountView.dataLen backingVault) == SPL_ACC_SIZE) ERR_BAD_SPL_VAULT
  let bvData := AccountView.dataPtr backingVault
  SolanaM.require (← pubkeyEq (bvData + SPL_ACC_OFF_MINT) (AccountView.keyPtr backingMint)) ERR_BAD_SPL_VAULT
  SolanaM.require (← pubkeyEq (bvData + SPL_ACC_OFF_OWNER) (AccountView.keyPtr vault)) ERR_BAD_SPL_VAULT
  let bvDelOpt   ← loadU32 bvData SPL_ACC_OFF_DELEGATE_OPT
  let bvState    ← loadU8  bvData SPL_ACC_OFF_STATE
  let bvCloseOpt ← loadU32 bvData SPL_ACC_OFF_CLOSE_AUTH_OPT
  SolanaM.require (bvDelOpt == 0 && bvState == 1 && bvCloseOpt == 0) ERR_BAD_SPL_VAULT

  -- Fund rent if needed (safe even if lamports were pre-sent to the PDA), allocate 112B, assign to self
  let curLamports ← AccountView.lamports vault
  if curLamports < rentLamports then
    systemTransfer sysProg payer vault (rentLamports - curLamports)
  systemAllocateVault sysProg vault bump
  systemAssignVault sysProg vault progId bump

  -- Re-check allocated size & write immutable Vault state
  SolanaM.require ((← AccountView.dataLen vault) == vaultDataSize) ERR_BAD_VAULT
  let vData := AccountView.dataPtr vault
  zeroWords vData 0 (vaultDataSize >>> 3)
  AccountView.writeDataU64 vault offMagic VAULT_MAGIC
  pubkeyCopy (vData + offTokenMint)    (AccountView.keyPtr tokenMint)
  pubkeyCopy (vData + offBackingMint)  (AccountView.keyPtr backingMint)
  pubkeyCopy (vData + offBackingVault) (AccountView.keyPtr backingVault)
  storeU16 vData offStayTaxBps stayTaxBps
  storeU16 vData offBuilderHarvestBps BUILDER_HARVEST_BPS.toUInt16
  AccountView.writeDataU8 vault offBump bump
  AccountView.writeDataU8 vault offTokenDecimals tokenDecimals

/-! ### Instruction 1 — `Harvest` (`DISC_HARVEST`, Permissionless) -/

/-- Accounts (15 — zero duplicate accounts; classic SPL Token used for both token A & B):
      0.  `vault`                (R) — PAWL Vault PDA (`["vault"]`)
      1.  `builder_treasury_ata` (W) — Hardcoded `BUILDER_TREASURY_ATA` (wSOL)
      2.  `meteora_prog`         (R) — Hardcoded `METEORA_DAMM_V2` (`cpamdp...`)
      3.  `pool_authority`       (R) — Meteora pool authority
      4.  `pool`                 (R) — Meteora DAMM v2 pool
      5.  `position`             (W) — Locked Meteora position account
      6.  `token_a_account`      (W) — Token A fee destination (PAWL ATA)
      7.  `token_b_account`      (W) — Token B fee destination — MUST equal `vault.backing_vault` (wSOL)
      8.  `token_a_vault`        (W) — Meteora pool token A vault
      9.  `token_b_vault`        (W) — Meteora pool token B vault
      10. `token_a_mint`         (R) — Token A mint
      11. `token_b_mint`         (R) — Token B mint — MUST equal `WSOL_MINT`
      12. `position_nft_account` (R) — Position NFT account owned by `vault` PDA
      13. `token_program`        (R) — Canonical classic SPL Token program (for both token A & B)
      14. `event_authority`      (R) — Meteora DAMM v2 `__event_authority` PDA
    Data (8 bytes): `disc:u64` -/
@[noinline] private def handleHarvest (a0 : AccountView) (progId : Ptr) : SolanaM Unit := do
  let vault              := a0
  let builderTreasuryAta ← AccountView.nextCursor vault
  let meteoraProg        ← AccountView.nextCursor builderTreasuryAta
  let poolAuthority      ← AccountView.nextCursor meteoraProg
  let pool               ← AccountView.nextCursor poolAuthority
  let position           ← AccountView.nextCursor pool
  let tokenAAccount      ← AccountView.nextCursor position
  let tokenBAccount      ← AccountView.nextCursor tokenAAccount
  let tokenAVault        ← AccountView.nextCursor tokenBAccount
  let tokenBVault        ← AccountView.nextCursor tokenAVault
  let tokenAMint         ← AccountView.nextCursor tokenBVault
  let tokenBMint         ← AccountView.nextCursor tokenAMint
  let positionNftAccount ← AccountView.nextCursor tokenBMint
  let tokenProgram       ← AccountView.nextCursor positionNftAccount
  let eventAuthority     ← AccountView.nextCursor tokenProgram

  checkVaultActive vault progId
  checkBuilderTreasuryAta builderTreasuryAta
  checkMeteoraProg meteoraProg
  checkTokenProg tokenProgram
  checkWsolMint tokenBMint

  -- Require token_b_account IS our wSOL backing vault and distinct from builderTreasuryAta
  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (vData + offBackingVault) (AccountView.keyPtr tokenBAccount)) ERR_BAD_SPL_VAULT
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr builderTreasuryAta) (AccountView.keyPtr tokenBAccount))) ERR_BAD_SPL_VAULT
  SolanaM.require ((← AccountView.dataLen tokenBAccount) == SPL_ACC_SIZE) ERR_BAD_SPL_VAULT
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr tokenBAccount) (AccountView.keyPtr tokenProgram)) ERR_BAD_SPL_VAULT

  let bump ← AccountView.readDataU8 vault offBump
  let builderBps ← loadU16 vData offBuilderHarvestBps

  -- Snapshot backing vault wSOL balance before CPI
  let beforeBal ← loadU64 (AccountView.dataPtr tokenBAccount) SPL_ACC_OFF_AMOUNT

  -- CPI: Meteora DAMM v2 `claim_position_fee` (15 accounts with `#[event_cpi]`, signed by `["vault", [bump]]`)
  -- Stack: 40B ix + 240B metas (15×16) + 840B infos (15×56) + 8B data + 56B seeds = 1184 bytes
  let buf ← stackAlloc 1184
  let metas := buf + 40
  let infos := buf + 280
  let data  := buf + 1120
  let sbuf  := buf + 1128
  storeU64 data 0 METEORA_CLAIM_FEE_DISC

  writeMeta (metas + 0)   poolAuthority      0 0
  writeMeta (metas + 16)  pool               0 0
  writeMeta (metas + 32)  position           1 0
  writeMeta (metas + 48)  tokenAAccount      1 0
  writeMeta (metas + 64)  tokenBAccount      1 0
  writeMeta (metas + 80)  tokenAVault        1 0
  writeMeta (metas + 96)  tokenBVault        1 0
  writeMeta (metas + 112) tokenAMint         0 0
  writeMeta (metas + 128) tokenBMint         0 0
  writeMeta (metas + 144) positionNftAccount 0 0
  writeMeta (metas + 160) vault              0 1
  writeMeta (metas + 176) tokenProgram       0 0
  writeMeta (metas + 192) tokenProgram       0 0
  writeMeta (metas + 208) eventAuthority     0 0
  writeMeta (metas + 224) meteoraProg        0 0

  writeAccountInfo (infos + 0)   poolAuthority
  writeAccountInfo (infos + 56)  pool
  writeAccountInfo (infos + 112) position
  writeAccountInfo (infos + 168) tokenAAccount
  writeAccountInfo (infos + 224) tokenBAccount
  writeAccountInfo (infos + 280) tokenAVault
  writeAccountInfo (infos + 336) tokenBVault
  writeAccountInfo (infos + 392) tokenAMint
  writeAccountInfo (infos + 448) tokenBMint
  writeAccountInfo (infos + 504) positionNftAccount
  writeAccountInfo (infos + 560) vault
  writeAccountInfo (infos + 616) tokenProgram
  writeAccountInfo (infos + 672) tokenProgram
  writeAccountInfo (infos + 728) eventAuthority
  writeAccountInfo (infos + 784) meteoraProg

  writeInstruction buf (AccountView.keyPtr meteoraProg) metas 15 data 8
  let signersArr ← writeVaultSigner sbuf bump
  let rc ← sysInvokeSignedC buf infos 15 signersArr 1
  SolanaM.require (rc == 0) rc

  -- Measure exact SOL fees landed in `backing_vault`
  let afterBal ← loadU64 (AccountView.dataPtr tokenBAccount) SPL_ACC_OFF_AMOUNT
  SolanaM.require (afterBal > beforeBal) ERR_ZERO_PAYOUT
  let claimed := afterBal - beforeBal

  -- Split immutably: `10%` to hardcoded `BUILDER_TREASURY_ATA`, `90%` stays permanently in `backing_vault`
  let builderShare ← mulDiv64 claimed builderBps.toUInt64 BPS_DENOM
  if builderShare > 0 then
    tokenTransferVaultSigned tokenProgram tokenBAccount builderTreasuryAta vault builderShare

/-! ### Instruction 2 — `Redeem` (`DISC_REDEEM`, Permissionless) -/

/-- Accounts (8):
      0. `user_authority`       (S) — Holder signing to burn their `$PAWL`
      1. `vault`                (R) — PAWL Vault PDA (`["vault"]`)
      2. `token_mint`           (W) — `$PAWL` SPL Mint (matches `vault.token_mint`)
      3. `backing_mint`         (R) — `wSOL` Mint (matches `vault.backing_mint`)
      4. `backing_vault`        (W) — PAWL wSOL Backing Vault (matches `vault.backing_vault`)
      5. `user_token_account`   (W) — User's `$PAWL` ATA
      6. `user_backing_account` (W) — User's `wSOL` ATA (`!= backing_vault`)
      7. `token_program`        (R) — Canonical SPL Token program
    Data (16 bytes): `disc:u64 || burn_amount:u64` -/
@[noinline] private def handleRedeem (a0 : AccountView) (progId ixPtr : Ptr) (ixLen : UInt64) :
    SolanaM Unit := do
  SolanaM.require (ixLen >= 16) ERR_BAD_DATA
  let userAuth      := a0
  let vault         ← AccountView.nextCursor userAuth
  let tokenMint     ← AccountView.nextCursor vault
  let backingMint   ← AccountView.nextCursor tokenMint
  let backingVault  ← AccountView.nextCursor backingMint
  let userTokenAcc  ← AccountView.nextCursor backingVault
  let userBackingAcc ← AccountView.nextCursor userTokenAcc
  let tokenProg     ← AccountView.nextCursor userBackingAcc

  SolanaM.require (← AccountView.isSigner userAuth) ERR_UNAUTHORIZED
  checkVaultActive vault progId
  checkTokenProg tokenProg

  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (vData + offTokenMint)    (AccountView.keyPtr tokenMint)) ERR_BAD_VAULT
  SolanaM.require (← pubkeyEq (vData + offBackingMint)  (AccountView.keyPtr backingMint)) ERR_BAD_VAULT
  SolanaM.require (← pubkeyEq (vData + offBackingVault) (AccountView.keyPtr backingVault)) ERR_BAD_SPL_VAULT
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr userBackingAcc) (AccountView.keyPtr backingVault))) ERR_BAD_SPL_VAULT
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr tokenMint) (AccountView.keyPtr tokenProg)) ERR_MINT_NOT_FIXED
  SolanaM.require ((← AccountView.dataLen tokenMint) == SPL_MINT_SIZE) ERR_MINT_NOT_FIXED
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr backingVault) (AccountView.keyPtr tokenProg)) ERR_BAD_SPL_VAULT
  SolanaM.require ((← AccountView.dataLen backingVault) == SPL_ACC_SIZE) ERR_BAD_SPL_VAULT

  let burnAmount ← loadU64 ixPtr 8
  let supply     ← loadU64 (AccountView.dataPtr tokenMint) SPL_MINT_OFF_SUPPLY
  let backing    ← loadU64 (AccountView.dataPtr backingVault) SPL_ACC_OFF_AMOUNT
  let stayTaxBps ← loadU16 vData offStayTaxBps

  SolanaM.require (burnAmount > 0 && supply > 0 && burnAmount <= supply && backing > 0) ERR_ZERO_PAYOUT

  -- Exact 128-bit floor math: `gross = ⌊backing * burn / supply⌋`, `stayTax = ⌊gross * stayTaxBps / 10000⌋`
  let gross   ← mulDiv64 backing burnAmount supply
  let stayTax ← mulDiv64 gross stayTaxBps.toUInt64 BPS_DENOM
  let payout  := gross - stayTax
  SolanaM.require (payout > 0) ERR_ZERO_PAYOUT

  -- Atomic burn FIRST, then pro-rata wSOL payout (stayTax remains permanently in `backingVault`)
  tokenBurn tokenProg userTokenAcc tokenMint userAuth burnAmount
  tokenTransferVaultSigned tokenProg backingVault userBackingAcc vault payout

/-! ### Top-Level Entrypoint (Strictly 3 Instructions) -/

def entrypoint (input : Ptr) : SolanaM Unit := do
  let (n, a0, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (ix.len >= 8) ERR_BAD_DATA
  let disc ← loadU64 ix.ptr 0
  if disc == DISC_INIT then
    SolanaM.require (n >= 6) Err.notEnoughAccountKeys
    handleInit a0 progId ix.ptr ix.len
  else if disc == DISC_HARVEST then
    SolanaM.require (n >= 15) Err.notEnoughAccountKeys
    handleHarvest a0 progId
  else if disc == DISC_REDEEM then
    SolanaM.require (n >= 8) Err.notEnoughAccountKeys
    handleRedeem a0 progId ix.ptr ix.len
  else
    SolanaM.fail ERR_BAD_DATA

end Pawl
