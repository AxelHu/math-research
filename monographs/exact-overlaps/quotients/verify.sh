#!/usr/bin/env bash
# Run from the repository root after "lake build CutOverlaps".
set -euo pipefail
# An existing search path can introduce stale objects from other projects.
unset LEAN_PATH LEAN_SRC_PATH
src="$(cd "$(dirname "$0")" && pwd)"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean="$(lake env which lean)"
checker="$(dirname "$lean")/leanchecker"
build="$(mktemp -d "$PWD/.lake/quotients.XXXXXXXX")"
export LEAN_PATH="$build:$(lake env printenv LEAN_PATH)"
echo "Checking with $lean in $build"
cp "$src/Quotients.lean" "$src/AuditQuotients.lean" "$build/"
"$lean" -R "$build" -j2 -t0 -DwarningAsError=true \
  -o "$build/Quotients.olean" "$build/Quotients.lean"
"$checker" -v Quotients
"$lean" -R "$build" -j2 -t0 -DwarningAsError=true "$build/AuditQuotients.lean"
