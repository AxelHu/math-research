#!/usr/bin/env bash
# Check the final angular coordinate changes on top of the 25 core modules.
set -euo pipefail
cd "$(dirname "$0")"
bin=$1
build=$(mktemp -d)
function clear_chart_objects() {
  rm -f -- "$build/Arc.olean" "$build/Arc.olean.private" "$build/Arc.olean.server" \
    "$build/Arc.ir" "$build/Arc.ilean"
  rmdir -- "$build"
}
trap clear_chart_objects EXIT
export LEAN_PATH="$build:$LEAN_PATH"
date --iso-8601=seconds
"$bin/lean" -t0 -j2 -DwarningAsError=true -o "$build/Arc.olean" Arc.lean
"$bin/leanchecker" -v Arc
date --iso-8601=seconds
echo 'PASS angle charts'
