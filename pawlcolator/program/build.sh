#!/usr/bin/env bash
# Builds and certifies build/pool.so.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p build; rm -f build/pool.so
lake build Pool lean-svm:lean-svm >/dev/null
P=.lake/packages
LEAN_PATH="$P/lean-svm/.lake/build/lib/lean:$P/percolator-lean/.lake/build/lib/lean:.lake/build/lib/lean" \
  "$P/lean-svm/.lake/build/bin/lean-svm" build Pool Pawlcolator.entrypoint -o build/pool.so --certify
shasum -a 256 build/pool.so; wc -c build/pool.so
