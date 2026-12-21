#!/usr/bin/env bash
set -euo pipefail
# Start in a Lean 4.29.0 environment with Mathlib on LEAN_PATH.
# An optional argument names a new directory for logs and objects.
root=$(cd "$(dirname "$0")/../../.." && pwd)
if [[ $# -gt 0 ]]; then
    mkdir "$1"
    run=$(cd "$1" && pwd)
else
    run=$(mktemp -d)
fi
echo "Fresh build in $run"
mkdir -p "$run"/{source/BarrierPhase,objects/BarrierPhase,logs,statements}
cp "$root"/formal/BarrierPhase.lean "$run/source/"
cp "$root"/formal/BarrierPhase/*.lean "$run/source/BarrierPhase/"
cp "$root"/papers/barrier-phase/{Statement,Audit}.lean "$run/statements/"
export LEAN_PATH="$run/objects:${LEAN_PATH:?Set LEAN_PATH to the Mathlib environment}"
export LEAN_NUM_THREADS=1
cd "$run/source"
lean --version
test -z "$(find . ../objects -name '*.olean' -print -quit)"
echo "Fresh sources and object directory contain no old Lean objects"
modules=(BarrierPhase/{Law,Taylor,Moments,Harmonic,Wave,Width,Geometry,Clipping,Gain,Success,Family,Recursion,Lower,LowerConstant,Contraction,UpperProfile,Upper,Asymptotic,TreeLaw,Arrival,InfinitePath,LinearBarrier,Twins,Selection,WidthFlow,Sensitivity,ThreeWidths,DensityLimit,DensityIdentification} BarrierPhase)
test "$(find . -name '*.lean' | wc -l)" = "${#modules[@]}"
for mod in "${modules[@]}"; do
    echo "lean -j1 -t0 -DwarningAsError=true -o ../objects/$mod.olean $mod.lean"
    nice -n 17 lean -j1 -t0 -DwarningAsError=true -o "../objects/$mod.olean" "$mod.lean"
done
echo 'STRICT_PASS'
for file in Statement Audit; do
    nice -n 17 lean -j1 -t0 -DwarningAsError=true "../statements/$file.lean" >"../logs/$file.log" 2>&1
    echo "$file PASS"
done
grep -F 'AXIOM_AUDIT_PASS' ../logs/Audit.log
nice -n 17 leanchecker -v BarrierPhase >../logs/replay.log 2>&1
for mod in "${modules[@]}"; do
    grep -Fxq "replaying ${mod//\//.}" ../logs/replay.log
done
echo "REPLAY_PASS ${#modules[@]} modules"
