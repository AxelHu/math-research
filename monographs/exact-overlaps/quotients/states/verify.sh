#!/usr/bin/env bash
# Run at the repository root after lake build CutOverlaps.
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
src="$(cd "$(dirname "$0")" && pwd)"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean="$(lake env which lean)"
checker="$(dirname "$lean")/leanchecker"
out="$(mktemp -d "$PWD/.lake/states.XXXXXXXX")"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
echo "Checking with $lean in $out"
cp "$src/../Quotients.lean" "$src/Retained.lean" "$src/Sharp.lean" "$src/Census.lean" "$src/Seams.lean" "$src/Unbounded.lean" "$src/AuditRetained.lean" "$out/"
for name in Quotients Retained Sharp Census Seams Unbounded; do
  "$lean" -R "$out" -j2 -t0 -DwarningAsError=true -o "$out/$name.olean" "$out/$name.lean"
  echo "Checked $name"
done
"$lean" -R "$out" -j2 -t0 -DwarningAsError=true -o "$out/AuditRetained.olean" "$out/AuditRetained.lean"
echo "Audit complete."
"$checker" --fresh -v AuditRetained
echo "FRESH_REPLAY_PASS AuditRetained"
