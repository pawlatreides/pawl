use litesvm::LiteSVM;
use sha2::{Digest, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;
use std::path::PathBuf;
use std::str::FromStr;

const DISC_INIT: u64 = 0x3154_4e49_4c57_4150; // "PAWLINT1"
const DISC_HARVEST: u64 = 0x3156_5248_4c57_4150; // "PAWLHRV1"
const DISC_REDEEM: u64 = 0x314d_4452_4c57_4150; // "PAWLRDM1"

const SYSTEM_PROG_ID: &str = "11111111111111111111111111111111";
const SPL_TOKEN_ID: &str = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
const WSOL_MINT_STR: &str = "So11111111111111111111111111111111111111112";
const METEORA_DAMM_V2_STR: &str = "cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG";
const METEORA_POOL_AUTH_STR: &str = "HLnpSz9h2S4hiLQ43rnSD9XkcUThA7B8hQMKmDaiTLcC";
const PAWL_PROGRAM_ID_STR: &str = "PAWL8V5e4PJCVpkpHrYaymhv7jEN6aqAUJGve1HZZn8";
const INIT_AUTHORITY_STR: &str = "AYgBXgNEnrveaQwo4xn2spCf6cq1L5WZkJy9xSpbD82p";
const BUILDER_TREASURY_ATA_STR: &str = "F8dLMm7G16EZyVB81V5hC79MEo96G3Tf3iuY9UwaeSn2";

fn addr(s: &str) -> Address {
    Address::from_str(s).expect("valid base58 pubkey")
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn anchor_account_disc(name: &str) -> [u8; 8] {
    let mut h = Sha256::new();
    h.update(format!("account:{name}").as_bytes());
    let digest = h.finalize();
    let mut out = [0u8; 8];
    out.copy_from_slice(&digest[..8]);
    out
}

fn make_spl_mint(
    supply: u64,
    decimals: u8,
    mint_auth: Option<Address>,
    freeze_auth: Option<Address>,
) -> Account {
    let mut data = vec![0u8; 82];
    if let Some(a) = mint_auth {
        data[0..4].copy_from_slice(&1u32.to_le_bytes());
        data[4..36].copy_from_slice(a.as_ref());
    }
    data[36..44].copy_from_slice(&supply.to_le_bytes());
    data[44] = decimals;
    data[45] = 1; // is_initialized
    if let Some(f) = freeze_auth {
        data[46..50].copy_from_slice(&1u32.to_le_bytes());
        data[50..82].copy_from_slice(f.as_ref());
    }
    Account {
        lamports: 1_461_600,
        data,
        owner: addr(SPL_TOKEN_ID),
        executable: false,
        rent_epoch: 0,
    }
}

fn make_spl_account(
    mint: Address,
    owner: Address,
    amount: u64,
    delegate: Option<Address>,
    close_auth: Option<Address>,
) -> Account {
    let mut data = vec![0u8; 165];
    data[0..32].copy_from_slice(mint.as_ref());
    data[32..64].copy_from_slice(owner.as_ref());
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    if let Some(d) = delegate {
        data[72..76].copy_from_slice(&1u32.to_le_bytes());
        data[76..108].copy_from_slice(d.as_ref());
        data[121..129].copy_from_slice(&amount.to_le_bytes());
    }
    data[108] = 1; // Initialized
    if mint == addr(WSOL_MINT_STR) {
        data[109..113].copy_from_slice(&1u32.to_le_bytes()); // is_native = Some(rent)
        data[113..121].copy_from_slice(&2_039_280u64.to_le_bytes());
    }
    if let Some(c) = close_auth {
        data[129..133].copy_from_slice(&1u32.to_le_bytes());
        data[133..165].copy_from_slice(c.as_ref());
    }
    let lamports = if mint == addr(WSOL_MINT_STR) {
        2_039_280 + amount
    } else {
        2_039_280
    };
    Account {
        lamports,
        data,
        owner: addr(SPL_TOKEN_ID),
        executable: false,
        rent_epoch: 0,
    }
}

fn read_spl_amount(svm: &LiteSVM, pk: &Address) -> u64 {
    let acc = svm.get_account(pk).expect("spl token account exists");
    u64::from_le_bytes(acc.data[64..72].try_into().unwrap())
}

fn read_spl_supply(svm: &LiteSVM, pk: &Address) -> u64 {
    let acc = svm.get_account(pk).expect("spl mint exists");
    u64::from_le_bytes(acc.data[36..44].try_into().unwrap())
}

fn setup_svm() -> (LiteSVM, Address, Address, Address) {
    let mut svm = LiteSVM::new().with_sigverify(false);
    let prog_id = addr(PAWL_PROGRAM_ID_STR);
    let launcher = addr(INIT_AUTHORITY_STR);

    let pawl_so = std::fs::read(repo_root().join("build/pawl.so"))
        .expect("build/pawl.so must be compiled first");
    svm.add_program(prog_id, &pawl_so)
        .expect("load pawl.so");

    let meteora_so = std::fs::read(repo_root().join("tests/svm/fixtures/meteora_damm_v2.so"))
        .expect("meteora_damm_v2.so fixture (dump from mainnet: solana program dump cpamdpZCGKUy5JxQXB4dcpGPiikHawvSWAd6mEn1sGG tests/svm/fixtures/meteora_damm_v2.so)");
    svm.add_program(addr(METEORA_DAMM_V2_STR), &meteora_so)
        .expect("load meteora_damm_v2.so");

    let (vault_pda, _bump) = Address::find_program_address(&[b"vault"], &prog_id);

    svm.airdrop(&launcher, 100_000_000_000).unwrap();
    // Ensure wSOL mint exists
    svm.set_account(addr(WSOL_MINT_STR), make_spl_mint(0, 9, None, None))
        .unwrap();

    (svm, prog_id, vault_pda, launcher)
}

fn build_init_ix(
    prog_id: Address,
    payer: Address,
    vault_pda: Address,
    token_mint: Address,
    backing_vault: Address,
    stay_tax_bps: u16,
    rent_lamports: u64,
) -> Instruction {
    let mut data = Vec::with_capacity(18);
    data.extend_from_slice(&DISC_INIT.to_le_bytes());
    data.extend_from_slice(&stay_tax_bps.to_le_bytes());
    data.extend_from_slice(&rent_lamports.to_le_bytes());
    Instruction {
        program_id: prog_id,
        accounts: vec![
            AccountMeta::new(payer, true),
            AccountMeta::new(vault_pda, false),
            AccountMeta::new_readonly(token_mint, false),
            AccountMeta::new_readonly(addr(WSOL_MINT_STR), false),
            AccountMeta::new_readonly(backing_vault, false),
            AccountMeta::new_readonly(addr(SYSTEM_PROG_ID), false),
        ],
        data,
    }
}

fn build_redeem_ix(
    prog_id: Address,
    user: Address,
    vault_pda: Address,
    token_mint: Address,
    backing_vault: Address,
    user_token_acc: Address,
    user_wsol_acc: Address,
    burn_amount: u64,
) -> Instruction {
    let mut data = Vec::with_capacity(16);
    data.extend_from_slice(&DISC_REDEEM.to_le_bytes());
    data.extend_from_slice(&burn_amount.to_le_bytes());
    Instruction {
        program_id: prog_id,
        accounts: vec![
            AccountMeta::new_readonly(user, true),
            AccountMeta::new_readonly(vault_pda, false),
            AccountMeta::new(token_mint, false),
            AccountMeta::new_readonly(addr(WSOL_MINT_STR), false),
            AccountMeta::new(backing_vault, false),
            AccountMeta::new(user_token_acc, false),
            AccountMeta::new(user_wsol_acc, false),
            AccountMeta::new_readonly(addr(SPL_TOKEN_ID), false),
        ],
        data,
    }
}

fn build_harvest_ix(
    prog_id: Address,
    vault_pda: Address,
    treasury_ata: Address,
    meteora_prog: Address,
    pool: Address,
    position: Address,
    token_a_account: Address,
    backing_vault: Address,
    token_a_vault: Address,
    token_b_vault: Address,
    token_a_mint: Address,
    position_nft_account: Address,
) -> Instruction {
    let (event_auth, _) =
        Address::find_program_address(&[b"__event_authority"], &addr(METEORA_DAMM_V2_STR));
    Instruction {
        program_id: prog_id,
        accounts: vec![
            AccountMeta::new_readonly(vault_pda, false),
            AccountMeta::new(treasury_ata, false),
            AccountMeta::new_readonly(meteora_prog, false),
            AccountMeta::new_readonly(addr(METEORA_POOL_AUTH_STR), false),
            AccountMeta::new_readonly(pool, false),
            AccountMeta::new(position, false),
            AccountMeta::new(token_a_account, false),
            AccountMeta::new(backing_vault, false),
            AccountMeta::new(token_a_vault, false),
            AccountMeta::new(token_b_vault, false),
            AccountMeta::new_readonly(token_a_mint, false),
            AccountMeta::new_readonly(addr(WSOL_MINT_STR), false),
            AccountMeta::new_readonly(position_nft_account, false),
            AccountMeta::new_readonly(addr(SPL_TOKEN_ID), false),
            AccountMeta::new_readonly(event_auth, false),
        ],
        data: DISC_HARVEST.to_le_bytes().to_vec(),
    }
}

fn send_tx_as(svm: &mut LiteSVM, ixs: &[Instruction], payer: Address) -> Result<u64, String> {
    let bh = svm.latest_blockhash();
    let msg = Message::new_with_blockhash(ixs, Some(&payer), &bh);
    let tx = Transaction::new_unsigned(msg);
    match svm.send_transaction(tx) {
        Ok(meta) => Ok(meta.compute_units_consumed),
        Err(e) => Err(format!("{:?}", e)),
    }
}

fn send_tx(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> Result<u64, String> {
    let bh = svm.latest_blockhash();
    let msg = Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &bh);
    let mut tx = Transaction::new_unsigned(msg);
    tx.sign(signers, bh);
    match svm.send_transaction(tx) {
        Ok(meta) => Ok(meta.compute_units_consumed),
        Err(e) => Err(format!("{:?}", e)),
    }
}

#[test]
fn test_init_guards_and_grief_resistance() {
    let (mut svm, prog_id, vault_pda, launcher) = setup_svm();
    let attacker = Keypair::new();
    svm.airdrop(&attacker.pubkey(), 10_000_000_000).unwrap();

    let fixed_mint = Keypair::new().pubkey();
    let mutable_mint = Keypair::new().pubkey();
    let freezable_mint = Keypair::new().pubkey();
    let backing_vault = Keypair::new().pubkey();
    let delegated_vault = Keypair::new().pubkey();
    let closeable_vault = Keypair::new().pubkey();

    svm.set_account(fixed_mint, make_spl_mint(100_000_000_000, 6, None, None)).unwrap();
    svm.set_account(mutable_mint, make_spl_mint(100_000_000_000, 6, Some(attacker.pubkey()), None)).unwrap();
    svm.set_account(freezable_mint, make_spl_mint(100_000_000_000, 6, None, Some(attacker.pubkey()))).unwrap();
    svm.set_account(backing_vault, make_spl_account(addr(WSOL_MINT_STR), vault_pda, 0, None, None)).unwrap();
    svm.set_account(delegated_vault, make_spl_account(addr(WSOL_MINT_STR), vault_pda, 0, Some(attacker.pubkey()), None)).unwrap();
    svm.set_account(closeable_vault, make_spl_account(addr(WSOL_MINT_STR), vault_pda, 0, None, Some(attacker.pubkey()))).unwrap();

    let rent = svm.minimum_balance_for_rent_exemption(112);

    // 1. Unauthorized caller cannot frontrun Init (6009)
    let ix = build_init_ix(prog_id, attacker.pubkey(), vault_pda, fixed_mint, backing_vault, 300, rent);
    assert!(send_tx(&mut svm, &[ix], &attacker, &[&attacker]).unwrap_err().contains("Custom(6009)"));

    // 2. Active mint_authority rejected (6004)
    let ix = build_init_ix(prog_id, launcher, vault_pda, mutable_mint, backing_vault, 300, rent);
    assert!(send_tx_as(&mut svm, &[ix], launcher).unwrap_err().contains("Custom(6004)"));

    // 3. Active freeze_authority rejected (6004)
    let ix = build_init_ix(prog_id, launcher, vault_pda, freezable_mint, backing_vault, 300, rent);
    assert!(send_tx_as(&mut svm, &[ix], launcher).unwrap_err().contains("Custom(6004)"));

    // 4. stay_tax_bps > 1000 rejected (6006)
    let ix = build_init_ix(prog_id, launcher, vault_pda, fixed_mint, backing_vault, 1001, rent);
    assert!(send_tx_as(&mut svm, &[ix], launcher).unwrap_err().contains("Custom(6006)"));

    // 5. Delegated backing vault rejected (6005)
    let ix = build_init_ix(prog_id, launcher, vault_pda, fixed_mint, delegated_vault, 300, rent);
    assert!(send_tx_as(&mut svm, &[ix], launcher).unwrap_err().contains("Custom(6005)"));

    // 6. Close-authority backing vault rejected (6005)
    let ix = build_init_ix(prog_id, launcher, vault_pda, fixed_mint, closeable_vault, 300, rent);
    assert!(send_tx_as(&mut svm, &[ix], launcher).unwrap_err().contains("Custom(6005)"));

    // 7. Grief-prefund vault PDA with 1000 lamports before Init -> Init STILL succeeds!
    svm.set_account(
        vault_pda,
        Account {
            lamports: 1000,
            data: vec![],
            owner: addr(SYSTEM_PROG_ID),
            executable: false,
            rent_epoch: 0,
        },
    ).unwrap();
    let ix = build_init_ix(prog_id, launcher, vault_pda, fixed_mint, backing_vault, 300, rent);
    let cu = send_tx_as(&mut svm, &[ix], launcher).expect("init succeeds even after lamport griefing");
    println!("Init succeeded ({cu} CU)");

    // 8. Re-initialization rejected (6002)
    let ix2 = build_init_ix(prog_id, launcher, vault_pda, fixed_mint, backing_vault, 500, rent);
    assert!(send_tx_as(&mut svm, &[ix2], launcher).unwrap_err().contains("Custom(6002)"));
}

#[test]
fn test_redeem_monotonic_floor_burn_and_solvency() {
    let (mut svm, prog_id, vault_pda, launcher) = setup_svm();
    let token_mint = Keypair::new().pubkey();
    let backing_vault = Keypair::new().pubkey();

    let total_supply: u64 = 100_000 * 1_000_000; // 100,000 PAWL (6 dec)
    let initial_sol: u64 = 50_000_000_000; // 50 SOL
    svm.set_account(token_mint, make_spl_mint(total_supply, 6, None, None)).unwrap();
    svm.set_account(backing_vault, make_spl_account(addr(WSOL_MINT_STR), vault_pda, initial_sol, None, None)).unwrap();

    let rent = svm.minimum_balance_for_rent_exemption(112);
    let init_ix = build_init_ix(prog_id, launcher, vault_pda, token_mint, backing_vault, 300, rent); // 3% stay tax
    send_tx_as(&mut svm, &[init_ix], launcher).unwrap();

    // Unknown discriminator rejected (6000)
    let bad_ix = Instruction {
        program_id: prog_id,
        accounts: vec![AccountMeta::new_readonly(launcher, true)],
        data: 0xdeadbeefcafebabeu64.to_le_bytes().to_vec(),
    };
    assert!(send_tx_as(&mut svm, &[bad_ix], launcher).unwrap_err().contains("Custom(6000)"));

    let u1 = Keypair::new();
    let u2 = Keypair::new();
    svm.airdrop(&u1.pubkey(), 1_000_000_000).unwrap();
    svm.airdrop(&u2.pubkey(), 1_000_000_000).unwrap();

    let u1_tok = Keypair::new().pubkey();
    let u1_wsol = Keypair::new().pubkey();
    let u2_tok = Keypair::new().pubkey();
    let u2_wsol = Keypair::new().pubkey();

    svm.set_account(u1_tok, make_spl_account(token_mint, u1.pubkey(), 10_000 * 1_000_000, None, None)).unwrap();
    svm.set_account(u1_wsol, make_spl_account(addr(WSOL_MINT_STR), u1.pubkey(), 0, None, None)).unwrap();
    svm.set_account(u2_tok, make_spl_account(token_mint, u2.pubkey(), 90_000 * 1_000_000, None, None)).unwrap();
    svm.set_account(u2_wsol, make_spl_account(addr(WSOL_MINT_STR), u2.pubkey(), 0, None, None)).unwrap();

    // User 1 redeems 10,000 PAWL (10% of supply) -> gross = 5 SOL, 3% stay tax = 0.15 SOL, payout = 4.85 SOL
    let b0 = read_spl_amount(&svm, &backing_vault) as u128;
    let s0 = read_spl_supply(&svm, &token_mint) as u128;

    let r1 = build_redeem_ix(prog_id, u1.pubkey(), vault_pda, token_mint, backing_vault, u1_tok, u1_wsol, 10_000 * 1_000_000);
    let cu = send_tx(&mut svm, &[r1], &u1, &[&u1]).expect("redeem 1 succeeds");
    println!("Redeem 1 succeeded ({cu} CU)");

    assert_eq!(read_spl_amount(&svm, &u1_wsol), 4_850_000_000);
    assert_eq!(read_spl_amount(&svm, &u1_tok), 0);
    let b1 = read_spl_amount(&svm, &backing_vault) as u128;
    let s1 = read_spl_supply(&svm, &token_mint) as u128;
    assert_eq!(b1, 45_150_000_000);
    assert_eq!(s1, 90_000 * 1_000_000);
    // Strict floor increase: b1 / s1 > b0 / s0
    assert!(b1 * s0 > b0 * s1, "floor MUST strictly increase on 3% stay tax");

    // User 2 redeems 40,000 PAWL
    let r2 = build_redeem_ix(prog_id, u2.pubkey(), vault_pda, token_mint, backing_vault, u2_tok, u2_wsol, 40_000 * 1_000_000);
    send_tx(&mut svm, &[r2], &u2, &[&u2]).expect("redeem 2 succeeds");
    let b2 = read_spl_amount(&svm, &backing_vault) as u128;
    let s2 = read_spl_supply(&svm, &token_mint) as u128;
    assert_eq!(s2, 50_000 * 1_000_000);
    assert!(b2 * s1 > b1 * s2, "floor MUST strictly increase again");

    // User 2 redeems final 50,000 PAWL (full drain solvency check)
    let r3 = build_redeem_ix(prog_id, u2.pubkey(), vault_pda, token_mint, backing_vault, u2_tok, u2_wsol, 50_000 * 1_000_000);
    send_tx(&mut svm, &[r3], &u2, &[&u2]).expect("final redeem succeeds");
    assert_eq!(read_spl_supply(&svm, &token_mint), 0);
}

#[test]
fn test_harvest_real_mainnet_meteora_damm_v2_cpi_and_atomic_arb() {
    let (mut svm, prog_id, vault_pda, launcher) = setup_svm();
    let token_mint = Keypair::new().pubkey();
    let backing_vault = Keypair::new().pubkey();
    let treasury_ata = addr(BUILDER_TREASURY_ATA_STR);

    let total_supply: u64 = 100_000 * 1_000_000;
    svm.set_account(token_mint, make_spl_mint(total_supply, 6, None, None)).unwrap();
    svm.set_account(backing_vault, make_spl_account(addr(WSOL_MINT_STR), vault_pda, 10_000_000_000, None, None)).unwrap();
    svm.set_account(treasury_ata, make_spl_account(addr(WSOL_MINT_STR), Keypair::new().pubkey(), 0, None, None)).unwrap();

    let rent = svm.minimum_balance_for_rent_exemption(112);
    let init_ix = build_init_ix(prog_id, launcher, vault_pda, token_mint, backing_vault, 300, rent);
    send_tx_as(&mut svm, &[init_ix], launcher).unwrap();

    // Construct genuine Meteora DAMM v2 Pool (1112B) + permanently-locked Position (408B)
    let pool = Keypair::new().pubkey();
    let position = Keypair::new().pubkey();
    let nft_mint = Keypair::new().pubkey();
    let position_nft_account = Keypair::new().pubkey();
    let token_a_vault = Keypair::new().pubkey();
    let token_b_vault = Keypair::new().pubkey();
    let vault_pawl_ata = Keypair::new().pubkey();

    let pool_auth = addr(METEORA_POOL_AUTH_STR);
    svm.set_account(nft_mint, make_spl_mint(1, 0, None, None)).unwrap();
    svm.set_account(position_nft_account, make_spl_account(nft_mint, vault_pda, 1, None, None)).unwrap();
    svm.set_account(token_a_vault, make_spl_account(token_mint, pool_auth, 85_000 * 1_000_000, None, None)).unwrap();
    svm.set_account(token_b_vault, make_spl_account(addr(WSOL_MINT_STR), pool_auth, 50_000_000_000, None, None)).unwrap();
    svm.set_account(vault_pawl_ata, make_spl_account(token_mint, vault_pda, 0, None, None)).unwrap();

    // Pool: 8B disc + 160B PoolFeesStruct + token_a_mint(32) + token_b_mint(32) + token_a_vault(32) + token_b_vault(32)
    let mut pool_data = vec![0u8; 8 + 1104];
    pool_data[0..8].copy_from_slice(&anchor_account_disc("Pool"));
    pool_data[168..200].copy_from_slice(token_mint.as_ref());
    pool_data[200..232].copy_from_slice(addr(WSOL_MINT_STR).as_ref());
    pool_data[232..264].copy_from_slice(token_a_vault.as_ref());
    pool_data[264..296].copy_from_slice(token_b_vault.as_ref());
    svm.set_account(
        pool,
        Account {
            lamports: 10_000_000,
            data: pool_data,
            owner: addr(METEORA_DAMM_V2_STR),
            executable: false,
            rent_epoch: 0,
        },
    ).unwrap();

    // Position: 8B disc + pool(32) + nft_mint(32) + fee_a_chk(32) + fee_b_chk(32) + fee_a_pending(8) + fee_b_pending(8) + ...
    let pending_sol_fees: u64 = 10_000_000_000; // 10 SOL accrued fees
    let mut pos_data = vec![0u8; 8 + 400];
    pos_data[0..8].copy_from_slice(&anchor_account_disc("Position"));
    pos_data[8..40].copy_from_slice(pool.as_ref());
    pos_data[40..72].copy_from_slice(nft_mint.as_ref());
    pos_data[144..152].copy_from_slice(&pending_sol_fees.to_le_bytes()); // fee_b_pending = 10 SOL
    pos_data[184..200].copy_from_slice(&1_000_000u128.to_le_bytes()); // permanent_locked_liquidity > 0
    svm.set_account(
        position,
        Account {
            lamports: 10_000_000,
            data: pos_data,
            owner: addr(METEORA_DAMM_V2_STR),
            executable: false,
            rent_epoch: 0,
        },
    ).unwrap();

    // Random unprivileged caller executes Harvest!
    let cranker = Keypair::new();
    svm.airdrop(&cranker.pubkey(), 1_000_000_000).unwrap();

    // Wrong Meteora program rejected (6008)
    let bad_prog_ix = build_harvest_ix(
        prog_id, vault_pda, treasury_ata, addr(SPL_TOKEN_ID), pool, position,
        vault_pawl_ata, backing_vault, token_a_vault, token_b_vault, token_mint, position_nft_account,
    );
    assert!(send_tx(&mut svm, &[bad_prog_ix], &cranker, &[&cranker]).unwrap_err().contains("Custom(6008)"));

    // Wrong treasury ATA rejected (6009)
    let fake_treasury = Keypair::new().pubkey();
    svm.set_account(fake_treasury, make_spl_account(addr(WSOL_MINT_STR), cranker.pubkey(), 0, None, None)).unwrap();
    let bad_tr_ix = build_harvest_ix(
        prog_id, vault_pda, fake_treasury, addr(METEORA_DAMM_V2_STR), pool, position,
        vault_pawl_ata, backing_vault, token_a_vault, token_b_vault, token_mint, position_nft_account,
    );
    assert!(send_tx(&mut svm, &[bad_tr_ix], &cranker, &[&cranker]).unwrap_err().contains("Custom(6009)"));

    // Real permissionless Harvest via unmodified mainnet Meteora DAMM v2 binary!
    let harv_ix = build_harvest_ix(
        prog_id, vault_pda, treasury_ata, addr(METEORA_DAMM_V2_STR), pool, position,
        vault_pawl_ata, backing_vault, token_a_vault, token_b_vault, token_mint, position_nft_account,
    );
    let cu = send_tx(&mut svm, &[harv_ix.clone()], &cranker, &[&cranker])
        .expect("Harvest CPI into real mainnet Meteora DAMM v2 MUST succeed");
    println!("Real Meteora DAMM v2 Harvest succeeded ({cu} CU)");

    // Exact 90/10 split: 10 SOL initial + 9 SOL vault share = 19 SOL; treasury = 1 SOL
    assert_eq!(read_spl_amount(&svm, &backing_vault), 19_000_000_000);
    assert_eq!(read_spl_amount(&svm, &treasury_ata), 1_000_000_000);
    assert_eq!(read_spl_amount(&svm, &token_b_vault), 40_000_000_000);

    // Calling Harvest again with 0 pending fees rejected (6007)
    svm.expire_blockhash();
    assert!(send_tx(&mut svm, &[harv_ix], &cranker, &[&cranker]).unwrap_err().contains("Custom(6007)"));

    // Now simulate 5 SOL more fees + 1-tx atomic [Harvest, Redeem] in ONE transaction!
    let mut pos_acc = svm.get_account(&position).unwrap();
    pos_acc.data[144..152].copy_from_slice(&5_000_000_000u64.to_le_bytes());
    svm.set_account(position, pos_acc).unwrap();

    let bot = Keypair::new();
    svm.airdrop(&bot.pubkey(), 1_000_000_000).unwrap();
    let bot_tok = Keypair::new().pubkey();
    let bot_wsol = Keypair::new().pubkey();
    svm.set_account(bot_tok, make_spl_account(token_mint, bot.pubkey(), 5_000 * 1_000_000, None, None)).unwrap();
    svm.set_account(bot_wsol, make_spl_account(addr(WSOL_MINT_STR), bot.pubkey(), 0, None, None)).unwrap();

    let atomic_harv = build_harvest_ix(
        prog_id, vault_pda, treasury_ata, addr(METEORA_DAMM_V2_STR), pool, position,
        vault_pawl_ata, backing_vault, token_a_vault, token_b_vault, token_mint, position_nft_account,
    );
    let atomic_rdm = build_redeem_ix(
        prog_id, bot.pubkey(), vault_pda, token_mint, backing_vault, bot_tok, bot_wsol, 5_000 * 1_000_000,
    );
    let cu_atomic = send_tx(&mut svm, &[atomic_harv, atomic_rdm], &bot, &[&bot])
        .expect("1-tx atomic Harvest + Redeem MUST succeed");
    println!("1-tx atomic [Harvest + Redeem] succeeded ({cu_atomic} CU)");

    // Harvest added +4.5 SOL to vault (19 -> 23.5 SOL) and +0.5 SOL to treasury (1.0 -> 1.5 SOL)
    // Bot redeemed 5% of supply -> gross = 23.5 * 5% = 1.175 SOL, 3% stay tax = 0.03525 SOL, payout = 1.13975 SOL
    assert_eq!(read_spl_amount(&svm, &treasury_ata), 1_500_000_000);
    assert_eq!(read_spl_amount(&svm, &bot_wsol), 1_139_750_000);
    assert_eq!(read_spl_amount(&svm, &backing_vault), 22_360_250_000);
    assert_eq!(read_spl_supply(&svm, &token_mint), 95_000 * 1_000_000);
}
