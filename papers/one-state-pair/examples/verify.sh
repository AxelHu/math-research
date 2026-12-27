#!/usr/bin/env bash
# Run from a built repository or the 27 December archive with both supplements.
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
src="$(cd "$(dirname "$0")" && pwd -P)"
mode="${1:---modules}"
case "$mode" in
  --modules|--fresh) ;;
  *) echo 'usage: bash verify.sh [--modules|--fresh]' >&2; exit 2 ;;
esac
test -f "papers/one-state-pair/centre/Centre.lean"
lean="$(lake env which lean)"
checker="$(dirname "$lean")/leanchecker"
out="$(mktemp -d "$PWD/.lake/pair-examples.XXXXXXXX")"
cp "papers/one-state-pair/centre/Centre.lean" "$out/"
cp "$src/../margins/Stability.lean" "$out/"
cp "$src"/{ClockSource,ClockExample,ObservedTests,WorkedValues,AuditExamples}.lean "$out/"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for name in Centre Stability ClockSource ClockExample ObservedTests WorkedValues AuditExamples; do
  "$lean" -j2 -t0 -DwarningAsError=true -R "$out" -o "$out/$name.olean" "$out/$name.lean"
  echo "Compiled $name"
done
if [[ "$mode" == --fresh ]]; then
  "$checker" --fresh -v AuditExamples
  echo 'FRESH_REPLAY_PASS AuditExamples'
else
  "$checker" -v Centre Stability ClockSource ClockExample ObservedTests WorkedValues AuditExamples
  echo 'MODULE_REPLAY_PASS Centre Stability ClockSource ClockExample ObservedTests WorkedValues AuditExamples'
fi
