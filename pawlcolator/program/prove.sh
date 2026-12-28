#!/usr/bin/env bash
# Checks every proof about the program. Prints only what concerns our own files.
set -uo pipefail
cd "$(dirname "$0")"
out=$(lake build Proofs 2>&1); code=$?
printf '%s\n' "$out" | grep -E "Proofs/|^error" | grep -v "^trace" | cut -c1-${WIDTH:-300}
if grep -rnw "sorry\|admit\|native_decide\|axiom" Proofs Pool; then echo "NOT DONE: a gap is left"; exit 1; fi
[ $code = 0 ] && echo "ALL PROOFS CHECKED"; exit $code
