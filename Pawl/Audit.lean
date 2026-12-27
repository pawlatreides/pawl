/-
  Pawl.Audit
  Prints the exact Lean kernel axiom dependencies for every formal theorem in `Pawl.Proofs`.
  Every theorem MUST depend strictly on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`)
  or empty axioms (`[]`), with zero `sorryAx`.
-/
import Pawl.Proofs

#print axioms Pawl.Proofs.discriminators_distinct
#print axioms Pawl.Proofs.meteora_disc_is_claim_position_fee_only
#print axioms Pawl.Proofs.builder_harvest_bps_is_ten_pct
#print axioms Pawl.Proofs.max_stay_tax_bounded
#print axioms Pawl.Proofs.entrypoint_rejects_unknown_disc
#print axioms Pawl.Proofs.entrypoint_rejects_short_data
#print axioms Pawl.Proofs.floor_monotone_non_decreasing
#print axioms Pawl.Proofs.floor_strictly_increases_on_tax
#print axioms Pawl.Proofs.universal_solvency
#print axioms Pawl.Proofs.redeem_fee_conservation
#print axioms Pawl.Proofs.harvest_split_conservation
#print axioms Pawl.Proofs.harvest_strictly_raises_backing
