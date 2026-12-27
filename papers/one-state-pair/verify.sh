#!/usr/bin/env bash
# Run from any directory after fetching the pinned Mathlib cache.
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
cd "$(dirname "$0")/../.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mode="${1:-build}"
case "$mode" in
  build) lake build OneStatePair ;;
  --after-build|--index-only) ;;
  *) echo 'usage: bash verify.sh [--after-build|--index-only]' >&2; exit 2 ;;
esac

# The standalone and Lake import names must refer to the same mathematics.
cmp monographs/exact-overlaps/quotients/Quotients.lean formal/TernaryProjections/Quotients.lean
lean="$(lake env which lean)"
out="$(mktemp -d "$PWD/.lake/pair.XXXXXXXX")"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
cp papers/one-state-pair/Audit.lean "$out/AuditPair.lean"
"$lean" -R "$out" -j2 -t0 -DwarningAsError=true -o "$out/AuditPair.olean" "$out/AuditPair.lean"
if [[ "$mode" != "--index-only" ]]; then
  "$(dirname "$lean")/leanchecker" --fresh -v AuditPair
  echo 'FRESH_REPLAY_PASS AuditPair'
fi
