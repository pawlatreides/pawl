# PAWL (`$PAWL`)

> **"The part that only lets it go up."**
> This means the SOL behind each token (`backing / supply`). The market price floats freely and can fall.

PAWL is a small Solana program written in **Lean 4** and compiled to sBPF v3 with [`lean-svm`](https://github.com/aeyakovenko/lean-svm). Trading fees from a permanently locked liquidity position fill a SOL vault. Burning PAWL pays a share of that vault.

- **Site:** [pawl.fund](https://pawl.fund)
- **Program:** `PAWL8V5e4PJCVpkpHrYaymhv7jEN6aqAUJGve1HZZn8` (frozen on mainnet, no upgrade authority)
- **Token mint:** `6AhN5e7UFjUX1CoQoGgYVYzHfQDYaHQJBLxFzZsRYay2`
- **All addresses:** [CONTRACTS.md](CONTRACTS.md)
- **In development:** [Pawlcolator](pawlcolator/README.md), a perp pool whose trading fees burn PAWL. Not deployed.

## Read this first

- **The vault starts empty.** It fills only from trading fees in the PAWL pool. How fast it grows depends on how much people trade.
- **Early on, burning pays far less than the sale price.** The locked liquidity doesn't back redemptions.
- **The market price can fall**, and you could lose most of what you put in.
- **The proofs have limits.** See [What is proven, and what isn't](#what-is-proven-and-what-isnt).
- **There has been no outside audit.**

---

## Mechanism

1. **Fixed Supply (`mint_authority == None`, `freeze_authority == None`):**
   Verified on-chain at one-time `Init`. Supply can never increase — it can only decrease via `Redeem`.
2. **Permissionless Meteora DAMM v2 SOL Fee Harvest (`Harvest`):**
   The permanently locked Meteora DAMM v2 Position NFT is owned by the canonical `["vault"]` PDA. Anyone can invoke `Harvest`, which CPIs **only** `claim_position_fee` (`0xd3a22185119a26b4` — zero `remove_liquidity` code exists anywhere in the binary) and splits exact `claimed = after - before`:
   - **`90%`** remains permanently in the PAWL `wSOL` Backing Vault (raising the SOL behind each token).
   - **`10%`** transfers to the hardcoded `BUILDER_TREASURY` `wSOL` ATA.
3. **Permissionless Atomic Burn & Redemption (`Redeem`):**
   Any `$PAWL` holder can call `Redeem(burn_amount)` at any time to permanently burn their tokens and receive their exact pro-rata share of the Backing Vault minus the immutable `stay_tax_bps` (`500` = `5%`), which stays in the vault for the remaining holders.
4. **Floor arbitrage:**
   Whenever `$PAWL` trades on Meteora below `floor × (1 - meteora_fee - stay_tax)`, anyone can profit by running `[Harvest, Meteora Swap(SOL → PAWL), Redeem(PAWL → SOL)]` in a single Solana transaction, which burns supply. It only happens if someone chooses to do it.

---

## Instructions (3 Total)

| Discriminator (LE ASCII) | Instruction | Access | Description |
|---|---|---|---|
| `PAWLINT1` | `Init` | One-time (`INIT_AUTHORITY`, anti-frontrun) | Allocates & initializes canonical `["vault"]` PDA (`112 B`), binds fixed-supply SPL mint & wSOL vault. Zero privileges remain after `Init`. |
| `PAWLHRV1` | `Harvest` | Permissionless | Claims Meteora DAMM v2 SOL fees via PDA-signed CPI (`claim_position_fee` only); splits `90%` Vault / `10%` Builder Treasury. |
| `PAWLRDM1` | `Redeem` | Permissionless | Atomically burns `burn_amount` of `$PAWL` and transfers exact `u128` pro-rata wSOL payout minus `stay_tax_bps`. |

---

## Fees

| Fee | Where it goes |
|---|---|
| Pool fee: `50%` at opening, falling to `2%` over 10 minutes, plus a dynamic fee when the price moves fast | `20%` to Meteora. The rest is split `90%` vault, `10%` builder treasury |
| `5%` of each redemption | Stays in the vault |
| `1%` on buys and burns made through pawl.fund | Builder treasury. Charged by the website, not by this program |

---

## What is proven, and what isn't

**Proven in Lean** (`0 sorry`, only the standard axioms `propext`, `Classical.choice` and `Quot.sound`):

- `floor_monotone_non_decreasing`: a redemption never lowers `backing / supply`.
- `floor_strictly_increases_on_tax`: it raises it whenever the stay tax is above zero.
- `universal_solvency`: a redemption never pays more than the vault holds.
- `redeem_fee_conservation`: `payout + stayTax = gross`.
- `harvest_split_conservation`: `builderShare + vaultShare = claimed`.
- `harvest_strictly_raises_backing`: every positive harvest adds SOL to the vault.
- `entrypoint_rejects_unknown_disc` and `entrypoint_rejects_short_data`: any other instruction is rejected.
- `meteora_disc_is_claim_position_fee_only`: the Meteora call is pinned to `claim_position_fee`.

The first six are about the arithmetic in `Pawl/Math.lean`.

**Certified by `lean-svm`:** translation, lowering, optimization, refinement and frame layout.

**Not proven or certified:**

- `Redeem` and `Harvest` end to end, including account checks and token transfers. They are covered by the LiteSVM tests instead.
- The `read-bounds` check, which `lean-svm` reports as `NOT CERTIFIED`.
- Meteora DAMM v2, SPL Token and Solana itself.

---

## Build and verify

You need [`elan`](https://github.com/leanprover/elan) (Lean) and the Solana CLI. The first build compiles `lean-svm` from source and takes several minutes.

```bash
# Build the proofs, audit the axioms, compile and certify the program
./scripts/verify.sh

# Compare it with the program on mainnet (the hashes should match)
solana program dump -u mainnet-beta PAWL8V5e4PJCVpkpHrYaymhv7jEN6aqAUJGve1HZZn8 /tmp/pawl_onchain.so
shasum -a 256 build/pawl.so /tmp/pawl_onchain.so
```

The LiteSVM tests also need Rust and a copy of the Meteora program:

```bash
mkdir -p tests/svm/fixtures
solana program dump -u mainnet-beta cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG tests/svm/fixtures/meteora_damm_v2.so
cargo test --manifest-path tests/svm/Cargo.toml -- --nocapture
```
