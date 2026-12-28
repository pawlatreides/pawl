import LeanSVM.Verify.TypedRecordForm
import Percolator.Incentives.VaultReceipt
import Pool.Constants

/-! The program's accounts. A receipt has toly's `VaultReceipt` layout. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM

svm_struct Pool marker "PWLP" error Percolator.PErr.invalidMagic where
  | bump      : u8     @ 4
  | isOpen    : u8     @ 5
  | reserved  : u16    @ 6
  | live      : u64    @ 8    -- shares on receipts
  | market    : pubkey @ 16
  | dex       : pubkey @ 48
  | portfolio : pubkey @ 80   -- the pool's account in the engine
  | money     : pubkey @ 112  -- the pool's own USDC account
  | quote     : pubkey @ 144  -- the pool's prices in PropAMM
  | adapter   : pubkey @ 176  -- where the market's Pyth price comes in

/-- A deposit after opening, until it is settled. It has the size of a receipt, and `Settle` turns it into one. -/
svm_struct Join marker "PJON" error Percolator.PErr.invalidMagic where
  | vault     : pubkey @ 8    -- the pool, at the same place as in a receipt
  | owner     : pubkey @ 40
  | amount    : u64    @ 72
  | atLeast   : u64    @ 80   -- the fewest shares that the depositor accepts
  | ready     : u64    @ 88

/-- `Settle` leaves the pool and the owner where they are, so both records must have them at the same place. -/
example : Join.vaultOff = Percolator.Incentives.VaultReceipt.vaultOff ∧
    Join.ownerOff = Percolator.Incentives.VaultReceipt.ownerOff ∧ Percolator.Incentives.VaultReceipt.size = 152 := by decide
end Pawlcolator
