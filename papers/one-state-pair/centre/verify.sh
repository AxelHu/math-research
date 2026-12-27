#!/usr/bin/env bash
# Invoke from the repository root after building OneStatePair.
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
src="$(cd "$(dirname "$0")" && pwd)"
lean="$(lake env which lean)"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
out="$(mktemp -d "$PWD/.lake/centre.XXXXXXXX")"
cp "$src/Centre.lean" "$out/"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
"$lean" -R "$out" -j2 -t0 -DwarningAsError=true -o "$out/Centre.olean" "$out/Centre.lean"
"$(dirname "$lean")/leanchecker" -v Centre
echo 'KERNEL_REPLAY_PASS Centre'
