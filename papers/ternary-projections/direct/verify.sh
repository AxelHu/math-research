#!/usr/bin/env bash
# From the root after lake build TernaryProjections.
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
src="$(cd "$(dirname "$0")" && pwd)"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean="$(lake env which lean)"
checker="$(dirname "$lean")/leanchecker"
out="$(mktemp -d "$PWD/.lake/triadic.XXXXXXXX")"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
echo "Checking with $lean in $out"
for name in TriadicBase PartitionNames BlockTests TriadicLaw GridLift AuditRoutes; do
  cp "$src/$name.lean" "$out/"
  "$lean" -R "$out" -j2 -t0 -DwarningAsError=true -o "$out/$name.olean" "$out/$name.lean"
  echo "Checked $name"
done
"$checker" --fresh -v AuditRoutes
echo "FRESH_REPLAY_PASS AuditRoutes"
