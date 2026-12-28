#!/usr/bin/env bash
# Do the proofs mean anything? Removes one check at a time from a copy of the program. Each time a proof must fail.
set -uo pipefail
cd "$(dirname "$0")"; here=$PWD; work=$(mktemp -d); trap 'rm -rf "$work"' EXIT
try() { # name | proof | file | text to remove | what to put there
  local d="$work/$1"; mkdir -p "$d/.lake"; cp -R Pool Pool.lean Proofs Proofs.lean lakefile.toml lake-manifest.json lean-toolchain "$d/"
  cp -R .lake/build "$d/.lake/build"; ln -s "$here/.lake/packages" "$d/.lake/packages"
  python3 - "$d/Pool/$3" "$4" "$5" <<'PY' || { echo "BAD   $1: text not found"; return; }
import sys
p,a,b=sys.argv[1:]; s=open(p).read()
if s.count(a)!=1: sys.exit(1)
open(p,'w').write(s.replace(a,b))
PY
  local P=.lake/packages out
  out=$(cd "$d" && export LEAN_PATH="$P/lean-svm/.lake/build/lib/lean:$P/percolator-lean/.lake/build/lib/lean:.lake/build/lib/lean" &&
    m=${3%.lean} && lean -R . -o ".lake/build/lib/lean/Pool/$m.olean" "Pool/$3" 2>&1 &&
    { [ "$m" = Price ] && for x in Settle Exit; do lean -R . -o ".lake/build/lib/lean/Pool/Actions/$x.olean" "Pool/Actions/$x.lean" 2>&1; done; true; } &&
    lean -R . -o .lake/build/lib/lean/Pool.olean Pool.lean 2>&1 &&
    for x in Records Math Common; do lean -R . -o ".lake/build/lib/lean/Proofs/$x.olean" "Proofs/$x.lean" 2>&1; done; lean "Proofs/$2.lean" 2>&1)
  if grep -q "error" <<<"$out"; then echo "ok    $1"; [ -n "${SHOW:-}" ] && grep error <<<"$out" | head -2 | cut -c1-160; else echo "MISS  $1: the proofs still pass"; fi
}
A=Actions
try exit-owner Exit $A/Exit.lean 'check (← same (VaultReceipt.q.owner receipt) (.account owner)) E.receipt' 'check true E.receipt' &
try exit-signer Exit $A/Exit.lean '(owner, { signer := true })' '(owner, {})' &
try exit-cushion Exit $A/Exit.lean 'Scalar.require (keep <= a.cash - pay) E.cushion' 'Scalar.require true E.cushion' &
try exit-early Exit $A/Exit.lean 'Scalar.require (a.ready <= slot) E.early' 'Scalar.require true E.early' &
wait
try settle-cap Settle $A/Settle.lean 'Scalar.require (total <= CAP) E.cap' 'Scalar.require true E.cap' &
try settle-pool Settle $A/Settle.lean 'check (← same (Join.q.vault join) (.account pool)) E.receipt' 'check true E.receipt' &
try price-gap Settle Price.lean '<= most) E.gap' '<= p.real) E.gap' &
try clock-size Settle Price.lean 'check (40 <= (← size clock)) E.account' '' &
try takeback-late TakeBack $A/TakeBack.lean 'Scalar.require (last < slot) E.late' 'Scalar.require true E.late' &
wait
try refund-shares Refund $A/Refund.lean '&& a.amount <= a.shares' '' &
try open-target Open $A/Open.lean 'check ((← Pool.q.live pool) == TARGET) E.target' 'check true E.target' &
try prices-feed MakePrices $A/MakePrices.lean 'check (← keyEqConst (Adapter.q.feedAccount adapter) FEED) E.price' 'check true E.price' &
try setup-delegate SetUp $A/SetUp.lean 'check ((← tag money 72) == 0) E.money' 'check true E.money' &
wait
