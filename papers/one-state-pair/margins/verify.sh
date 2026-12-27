#!/usr/bin/env bash
# Run from a built repository or the 27 December archive with OneStatePair.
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
out="$(mktemp -d "$PWD/.lake/margins.XXXXXXXX")"
cp "papers/one-state-pair/centre/Centre.lean" "$out/"
cp "$src"/{Retention,Endpoint,Stability,AuditMargins}.lean "$out/"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
for name in Centre Retention Endpoint Stability AuditMargins; do
  "$lean" -j2 -t0 -DwarningAsError=true -R "$out" -o "$out/$name.olean" "$out/$name.lean"
  echo "Compiled $name"
done
if [[ "$mode" == --fresh ]]; then
  "$checker" --fresh -v AuditMargins
  echo 'FRESH_REPLAY_PASS AuditMargins'
else
  "$checker" -v Centre Retention Endpoint Stability AuditMargins
  echo 'MODULE_REPLAY_PASS Centre Retention Endpoint Stability AuditMargins'
fi
