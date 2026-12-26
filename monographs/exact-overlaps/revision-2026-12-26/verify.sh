#!/usr/bin/env bash
# From the repository root, after "lake build CutOverlaps".
set -euo pipefail
# An existing search path can introduce stale objects from other projects.
unset LEAN_PATH LEAN_SRC_PATH
src="$(cd "$(dirname "$0")" && pwd)"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean="$(lake env which lean)"
checker="$(dirname "$lean")/leanchecker"
build="$(mktemp -d "$PWD/.lake/numbered.XXXXXXXX")"
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
echo "Checking with $lean in $build"
mkdir "$build/Verified"
cp "$src/Numbered.lean" "$src/ProjectCheck.lean" "$build/"
readers=()
for sheet in Line Attractors Domain Conformal Similarity Compatibility Boundary; do
  cp "papers/cut-overlaps/$sheet.lean" "$build/Verified/"
  "$lean" -j1 -t0 -DwarningAsError=true -R "$build" \
    -o "$build/Verified/$sheet.olean" "$build/Verified/$sheet.lean" > "$build/$sheet.log" \
    || { cat "$build/$sheet.log" >&2; exit 1; }
  readers+=("Verified.$sheet")
  echo "Checked $sheet"
done
for audit in Numbered ProjectCheck; do
  "$lean" -j1 -t0 -DwarningAsError=true -R "$build" "$build/$audit.lean" > "$build/$audit.log" \
    || { cat "$build/$audit.log" >&2; exit 1; }
  grep -E 'Numbered theorem audit passed|_PASS ' "$build/$audit.log"
done
printf '%s\n' "${readers[@]}" | xargs -P1 -n3 "$checker" -v
