#!/usr/bin/env bash
# Deterministic build, formal proof check, axiom audit, and sBPF certification for PAWL.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

echo "=== 1. Building PAWL Lean 4 modules & proofs (0 sorry) ==="
lake build Pawl Pawl.Audit @lean-svm/lean-svm

echo "=== 2. Auditing axioms (must be strictly standard Lean axioms) ==="
AXIOM_OUT="$(lake env lean Pawl/Audit.lean 2>&1)"
echo "$AXIOM_OUT"
if echo "$AXIOM_OUT" | grep -qE "sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler"; then
  echo "ERROR: non-standard axiom detected!"
  exit 1
fi

echo "=== 3. Compiling & certifying PAWL sBPF v3 ELF ==="
mkdir -p build
lake env .lake/packages/lean-svm/.lake/build/bin/lean-svm build Pawl.Vault Pawl.entrypoint -o build/pawl.so --certify

echo "=== 4. Running strict frame layout certification ==="
lake env .lake/packages/lean-svm/.lake/build/bin/lean-svm certify Pawl.Vault Pawl.entrypoint --check-frame-layout build/pawl.so

echo "=== 5. Artifact hash ==="
shasum -a 256 build/pawl.so
ls -lh build/pawl.so
