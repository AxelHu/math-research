#!/usr/bin/env bash
# Check the application on top of the pinned #162 library.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
rev=00f485bc6e1b5adb3c359e3415c59ddf3c77cc83
export LEAN_NUM_THREADS=2
flags=(-t0 -j2 -DwarningAsError=true)
if [[ $# != 1 ]]; then
  echo "Usage: bash verify.sh PATH_TO_MATH_RESEARCH_OR_--overlay" >&2
  exit 1
fi
if [[ $1 != --overlay ]]; then
  cd "$1"
  test "$(git rev-parse HEAD)" = "$rev"
  git diff --exit-code HEAD -- formal papers/multiplicative-convolutions lean-toolchain lakefile.toml lake-manifest.json
  unset LEAN_PATH LEAN_SRC_PATH
  lake build MultiplicativeConvolutions
  python3 -B papers/multiplicative-convolutions/check_coverage.py
  lake env lean "${flags[@]}" papers/multiplicative-convolutions/Audit.lean
  LEAN_PATH=$(lake env printenv LEAN_PATH)
  export LEAN_PATH
  bin=$(lake env lean --print-prefix)/bin
else
  : "${LEAN_PATH:?the validated library and its dependencies must use absolute paths}"
  unset LEAN_SRC_PATH
  bin=$(lean --print-prefix)/bin
fi
"$bin/lean" --version | grep -F 'version 4.29.0,'
modules=(
  CornerLaw
  CornerDifference
  CornerRadial
  CornerPositive
  CornerSmall
  CornerGap
  CornerQuarter
  CornerCriterion
  CornerLevels
  CornerExact
  CornerHull
  CornerMass
  CornerUniform
  CornerPrice
  CornerCosts
  CornerSeparation
  CornerHoles
  CornerDensity
  CornerTangent
  CornerChart
  CornerNinth
  CornerSupport
  CornerSource
  CornerAngles
  CornerTheorem
)
cd "$here"
build=$(mktemp -d)
export LEAN_PATH="$build:$LEAN_PATH"
function clear_verified_objects() {
  for mod in "${modules[@]}"; do
    rm -f -- "$build/$mod.olean" "$build/$mod.olean.private" "$build/$mod.olean.server" \
      "$build/$mod.ir" "$build/$mod.ilean"
  done
  rmdir -- "$build"
}
trap clear_verified_objects EXIT
date --iso-8601=seconds
for mod in "${modules[@]}"; do
  echo "BUILD $mod"
  "$bin/lean" "${flags[@]}" -o "$build/$mod.olean" "$mod.lean"
done
date --iso-8601=seconds
"$bin/lean" "${flags[@]}" Routes.lean
date --iso-8601=seconds
"$bin/leanchecker" -v --fresh CornerTheorem
date --iso-8601=seconds
bash "$here/check_chart.sh" "$bin"
echo 'PASS application'
