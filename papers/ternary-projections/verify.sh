#!/usr/bin/env bash
# Run with Bash after fetching the pinned Mathlib cache.
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
cd "$(dirname "$0")/../.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
mode="${1:-build}"
case "$mode" in
  build) lake build TernaryProjections ;;
  --after-build|--index-only) ;;
  *) echo 'usage: bash verify.sh [--after-build|--index-only]' >&2; exit 2 ;;
esac

lake env lean -j2 -t0 -DwarningAsError=true papers/ternary-projections/Audit.lean
if [[ "$mode" != "--index-only" ]]; then
  lake env leanchecker --fresh -v TernaryProjections
fi
python3 -B tools/check_ternary_interval.py
python3 -B tools/check_ternary_projections.py
python3 -B tools/check_ternary_third.py
