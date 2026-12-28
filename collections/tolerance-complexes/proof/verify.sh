#!/usr/bin/env bash
# bash verify.sh /path/to/entropy-and-tensors
# Alternatively use --overlay with a previously validated absolute LEAN_PATH.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
rev=718c7450b1c71325da75f55ed386fa8d35541c4d
export LEAN_NUM_THREADS=2
flags=(-t0 -j2 -DwarningAsError=true)
if [[ $# != 1 ]]; then
  echo "Usage: bash verify.sh CHECKOUT_OR_--overlay" >&2
  exit 1
fi
if [[ $1 != --overlay ]]; then
  cd "$1"
  test "$(git rev-parse HEAD)" = "$rev"
  git diff --exit-code HEAD -- formal papers lean-toolchain lakefile.toml lake-manifest.json
  unset LEAN_PATH LEAN_SRC_PATH
  lake build ToleranceTrees LerayColours TolerancePairs ToleranceClocks
  LEAN_PATH=$(lake env printenv LEAN_PATH)
  export LEAN_PATH
  bin=$(lake env lean --print-prefix)/bin
else
  : "${LEAN_PATH:?use an absolute search path for the verified library and its dependencies}"
  bin=$(lean --print-prefix)/bin
fi
"$bin/lean" --version | grep -F 'version 4.29.0,'
modules=(SingletonClock GraphBound SingletonTransfer IncidenceBridge OneBudget ExtremalGrid Permission Price Profile ProfileSharp LinkSharp)
build=$(mktemp -d)
function remove_temporary_objects() {
  for mod in "${modules[@]}"; do
    rm -f -- "$build/$mod.olean" "$build/$mod.olean.private" "$build/$mod.olean.server" \
      "$build/$mod.ir" "$build/$mod.ilean"
  done
  rmdir -- "$build"
}
trap remove_temporary_objects EXIT
cd "$here"
unset LEAN_SRC_PATH
export LEAN_PATH="$LEAN_PATH:$build"
date --iso-8601=seconds
for mod in "${modules[@]}"; do
  echo "BUILD $mod"
  "$bin/lean" "${flags[@]}" -o "$build/$mod.olean" "$mod.lean"
done
date --iso-8601=seconds
"$bin/lean" "${flags[@]}" Routes.lean
date --iso-8601=seconds
"$bin/leanchecker" -v "${modules[@]}"
date --iso-8601=seconds
echo 'PASS supplement'
