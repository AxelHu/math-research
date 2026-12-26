#!/usr/bin/env bash
# From the repository root after lake build CutOverlaps, or from the
# root of a matching offline monograph bundle after the same build.
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
src="$(cd "$(dirname "$0")" && pwd)"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean="$(lake env which lean)"
checker="$(dirname "$lean")/leanchecker"
out="$(mktemp -d "$PWD/.lake/competition.XXXXXXXX")"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
echo "Checking with $lean in $out"
cp "$src/../Quotients.lean" "$src/Competition.lean" "$src/Delayed.lean" "$src/AuditCompetition.lean" "$out/"
for name in Quotients Competition Delayed; do
  "$lean" -R "$out" -j2 -t0 -DwarningAsError=true -o "$out/$name.olean" "$out/$name.lean"
  echo "Checked $name"
done
"$checker" -v Quotients Competition Delayed
"$lean" -R "$out" -j2 -t0 -DwarningAsError=true "$out/AuditCompetition.lean"
