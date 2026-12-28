import Pool.Actions.SetUp
import Pool.Actions.MakePortfolio
import Pool.Actions.MakePrices
import Pool.Actions.Deposit
import Pool.Actions.Refund
import Pool.Actions.Open
import Pool.Actions.Join
import Pool.Actions.Settle
import Pool.Actions.TakeBack
import Pool.Actions.RequestExit
import Pool.Actions.Exit

/-! # The Pawlcolator pool: the program is this table. Not reviewed. Do not deploy it for public money. -/
set_option autoImplicit false

namespace Pawlcolator
open LeanSVM LeanSVM.Input LeanSVM.Verify

def rows : CheckedDispatch.OpcodeRows := [(0, setUpEntry), (1, depositEntry), (2, refundEntry), (3, openEntry),
  (4, makePortfolioEntry), (5, makePricesEntry), (6, makeJoinEntry), (7, settleEntry), (8, takeBackEntry),
  (9, requestExitEntry), (10, exitEntry)]

def dispatch (input : Ptr) : SolanaM Unit := unroll_entry (CheckedDispatch.dispatchRows rows E.opcode input)
theorem dispatch_rows : dispatch = CheckedDispatch.dispatchRows rows E.opcode := rfl
def entrypoint (input : Ptr) (s : SvmState) : UInt64 × SvmState := SolanaM.runEntry (dispatch input) s
end Pawlcolator
