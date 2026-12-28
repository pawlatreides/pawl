# PAWL — Deployed Contracts & On-Chain Verification

Every address below can be verified independently against on-chain state and reproducible local builds.

## Core Addresses

| Component | Address | Verification |
|---|---|---|
| **PAWL Program ID** | `PAWL8V5e4PJCVpkpHrYaymhv7jEN6aqAUJGve1HZZn8` | Permanently frozen (`Authority: none`, SHA-256 `e3ced5052621cf8cb9cd12e3d781b9ea855f8c47e5ada57074d0684fb2acaebd`) |
| **PAWL Vault PDA (`["vault"]`)** | `uCwTKuWcUBXJiEdvD6LVCWzgZyMQqWzYLVgS8LJjVDY` | Initialized on Mainnet (`stay_tax_bps = 500` = `5%`, immutable) |
| **PAWL Backing Vault (`wSOL` ATA)** | `BGHTEv62LsVQNaFKd141pEpMG5DSwHgd3TMXnB4C2JUA` | Owner = Vault PDA, `delegate: null`, `close_authority: null` |
| **`$PAWL` Token Mint** | `6AhN5e7UFjUX1CoQoGgYVYzHfQDYaHQJBLxFzZsRYay2` | `100,000` fixed supply, `6` decimals, `mint_authority: null`, `freeze_authority: null`, metadata locked |
| **Lean Launch Presale** | `GAoLsmnbxujstunEJ8CUKA3YyZFvUBjQrP8ZpjEUdTjr` | `25–45 SOL` pro-rata, `5 SOL` wallet cap, `24h`, `51.28% / 48.72%` (sale price equals opening price) — [Presale Page](https://leanclient.app/presales/GAoLsmnbxujstunEJ8CUKA3YyZFvUBjQrP8ZpjEUdTjr) |
| **Meteora DAMM v2 Program** | `cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG` | Official Meteora `cp_amm` (`claim_position_fee` CPI only) |
| **Wrapped SOL Mint** | `So11111111111111111111111111111111111111112` | Classic SPL Token |
| **Lean Launch Program (Meteora)** | `5QF8ShqABQuYEyA1WESXtKYKVmvAVTD1cBgQtJAUbyDq` | Frozen (`build_sha256: 7932bffd0748c69e1a39a0348690b999986f8455687b3d9998437777e7720792`) |
| **Meteora DAMM v2 Pool** | *Created at `Finalize` (T+24h)* | `50% → 2%` over 10m + dynamic fee, SOL-only, LP permanently locked to Vault PDA |
| **Builder Treasury `wSOL` ATA** | `F8dLMm7G16EZyVB81V5hC79MEo96G3Tf3iuY9UwaeSn2` | Receives immutable `10%` of harvested Meteora SOL fees |

## Verify On-Chain Bytecode Locally

```bash
# 1. Reproducibly compile and certify from Lean 4 source
./scripts/verify.sh

# 2. Dump deployed program from Solana and compare SHA-256
solana program dump -u mainnet-beta PAWL8V5e4PJCVpkpHrYaymhv7jEN6aqAUJGve1HZZn8 /tmp/pawl_onchain.so
shasum -a 256 build/pawl.so /tmp/pawl_onchain.so

# 3. Confirm upgrade authority is permanently revoked (Authority: none)
solana program show -u mainnet-beta PAWL8V5e4PJCVpkpHrYaymhv7jEN6aqAUJGve1HZZn8
```
