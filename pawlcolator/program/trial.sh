#!/usr/bin/env bash
# Builds build/pool-trial.so: the same program with small numbers and short waits, for our own money only.
set -euo pipefail
cd "$(dirname "$0")"
T="$(mktemp -d)"; trap 'rm -rf "$T"' EXIT
cp -Rc . "$T/p"
set_to() { # name, value
  perl -0pi -e "s/(def $1 : UInt64 := )[0-9_]+/\${1}$2/ or die 'no $1'" "$T/p/Pool/Constants.lean"
}
set_to TARGET 100_000_000      # $100
set_to CAP 500_000_000         # $500
set_to MAX_OI 1_710_000        # 1.71 SOL on each side, about $100
set_to WAIT 10_000             # about 36 minutes
set_to WINDOW 20_000           # about 72 minutes
diff Pool/Constants.lean "$T/p/Pool/Constants.lean" || true
"$T/p/build.sh" | grep -E "CERTIF|pool.so"
cp "$T/p/build/pool.so" build/pool-trial.so
