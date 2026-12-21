#!/usr/bin/env bash
# Run under lake env after building the three entry-point libraries.
set -euo pipefail

if [ "$#" -ne 1 ]; then
    echo "Usage: lake env bash papers/moving-exceptions/verify-links.sh NEW_OUTPUT_DIRECTORY" >&2
    exit 2
fi

source_root=$(cd "$(dirname "$0")" && pwd)
mkdir -- "$1"
out=$(cd "$1" && pwd)
mkdir "$out/MovingLinks"
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1

modules=(
    ParameterWindows AddressProduct SimilarityData
    MatrixParameters FrameStrict StoppedStrict
    MotionDecay LocalMotion SourceGain ParameterCell
    SummedGain AveragedPower FullCell PatchCell
)
for module in "${modules[@]}"; do
    lean --root="$source_root" -j1 -t0 -DwarningAsError=true -o "$out/MovingLinks/$module.olean" "$source_root/MovingLinks/$module.lean"
    echo "PASS MovingLinks.$module"
done
lean --root="$source_root" -j1 -t0 -DwarningAsError=true -o "$out/MovingLinks.olean" "$source_root/MovingLinks.lean"
lean --root="$source_root" -j1 -t0 -DwarningAsError=true "$source_root/LinksAudit.lean"
leanchecker -v MovingLinks
