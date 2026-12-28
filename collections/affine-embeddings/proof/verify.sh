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
  lake build WeakEmbeddings AffineEmbeddings AdditiveGrowth
  for paper in affine-embeddings weak-embeddings; do
    for src in Statement Audit; do
      lake env lean "${flags[@]}" "papers/$paper/$src.lean"
    done
  done
  LEAN_PATH=$(lake env printenv LEAN_PATH)
  export LEAN_PATH
  bin=$(lake env lean --print-prefix)/bin
else
  : "${LEAN_PATH:?use an absolute search path for the verified library and its dependencies}"
  bin=$(lean --print-prefix)/bin
fi
"$bin/lean" --version | grep -F 'version 4.29.0,'
build=$(mktemp -d)
trap 'rm -f -- "$build/Bridge.olean" "$build/Bridge.olean.private" "$build/Bridge.olean.server" "$build/Bridge.ir" "$build/Bridge.ilean" && rmdir -- "$build"' EXIT
cd "$here"
"$bin/lean" "${flags[@]}" -o "$build/Bridge.olean" Bridge.lean
export LEAN_PATH="$build:$LEAN_PATH"
"$bin/leanchecker" -v Bridge
"$bin/lean" "${flags[@]}" Routes.lean
echo 'PASS supplement'
