# PAWL (`$PAWL`) — Sovereign SOL-Backed Floor Reserve

> **"The part that only lets it go up."**
> *Strictly referring to the redeemable SOL floor per token. Market price floats freely and can fall; the on-chain redeemable SOL floor (`backing / supply`) is mathematically non-decreasing.*

Minimal, immutable, zero-admin Solana program written in **Lean 4**, compiled directly to certified sBPF v3 bytecode via [`lean-svm`](https://github.com/aeyakovenko/lean-svm), with machine-checked formal proofs (`0 sorry`, strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`).

---

## Mechanism

1. **Fixed Supply (`mint_authority == None`, `freeze_authority == None`):**
   Verified on-chain at one-time `Init`. Supply can never increase — it can only decrease via `Redeem`.
2. **Permissionless Meteora DAMM v2 SOL Fee Harvest (`Harvest`):**
   The permanently locked Meteora DAMM v2 Position NFT is owned by the canonical `["vault"]` PDA. Anyone can invoke `Harvest`, which CPIs **only** `claim_position_fee` (`0xd3a22185119a26b4` — zero `remove_liquidity` code exists anywhere in the binary) and splits exact `claimed = after - before`:
   - **`90%`** remains permanently in the PAWL `wSOL` Backing Vault (raising the hard SOL floor per token).
   - **`10%`** transfers to the hardcoded `BUILDER_TREASURY` `wSOL` ATA.
3. **Permissionless Atomic Burn & Redemption (`Redeem`):**
   Any `$PAWL` holder can call `Redeem(burn_amount)` at any time to permanently burn their tokens and receive their exact pro-rata share of the Backing Vault minus the immutable `stay_tax_bps` (which stays in the vault, strictly ratcheting the floor upward for all remaining holders).
4. **Atomic Floor Defense:**
   Whenever `$PAWL` trades on Meteora below `floor × (1 - meteora_fee - stay_tax)`, any arbitrageur can atomically `[Harvest, Meteora Swap(SOL → PAWL), Redeem(PAWL → SOL)]` in a single Solana transaction — permanently burning supply and defending the floor.

---

## Instructions (3 Total)

| Discriminator (LE ASCII) | Instruction | Access | Description |
|---|---|---|---|
| `PAWLINT1` | `Init` | One-time (`INIT_AUTHORITY`, anti-frontrun) | Allocates & initializes canonical `["vault"]` PDA (`112 B`), binds fixed-supply SPL mint & wSOL vault. Zero privileges remain after `Init`. |
| `PAWLHRV1` | `Harvest` | Permissionless | Claims Meteora DAMM v2 SOL fees via PDA-signed CPI (`claim_position_fee` only); splits `90%` Vault / `10%` Builder Treasury. |
| `PAWLRDM1` | `Redeem` | Permissionless | Atomically burns `burn_amount` of `$PAWL` and transfers exact `u128` pro-rata wSOL payout minus `stay_tax_bps`. |

---

## Formal Proofs (`Pawl/Proofs.lean`, `0 sorry`)

- `floor_monotone_non_decreasing` — `(backing - payout) * supply ≥ backing * (supply - burn)` for every redemption.
- `floor_strictly_increases_on_tax` — strictly `>` whenever `stayTax > 0`.
- `universal_solvency` — `payout ≤ backing` for all `burn ≤ supply`.
- `redeem_fee_conservation` — `payout + stayTax = gross`.
- `harvest_split_conservation` — `builderShare + vaultShare = claimed`.
- `harvest_strictly_raises_backing` — every positive Meteora harvest strictly increases vault backing.
- `entrypoint_rejects_unknown_disc` & `entrypoint_rejects_short_data` — zero hidden instructions or admin paths.
- `meteora_disc_is_claim_position_fee_only` — pinned to exact Anchor `global:claim_position_fee` sighash.

---

## Reproducible Build, Certification & LiteSVM Verification

```bash
# 1. Build proofs, audit axioms, compile & certify sBPF ELF
./scripts/verify.sh

# 2. Run LiteSVM tests (against real mainnet SPL Token & Meteora DAMM v2 ELFs)
cargo test --manifest-path tests/svm/Cargo.toml -- --nocapture
```

See [CONTRACTS.md](CONTRACTS.md) for all deployed addresses, PDAs, and on-chain byte-comparison commands.
