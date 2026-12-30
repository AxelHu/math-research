#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
D=formal/NormWires
mkdir -p "$D/.local/build/NormWires"
bash "$D/lean.sh" --version
for name in Incidence Budget Correction Parity Sharp; do
  echo "Compiling NormWires.$name"
  bash "$D/lean.sh" "$D/$name.lean" -o "$D/.local/build/NormWires/$name.olean"
done
echo "Compiling NormWires"
bash "$D/lean.sh" "$D.lean" -o "$D/.local/build/NormWires.olean"
python3 "$D/audit.py" NormWires > "$D/.local/Audit.lean"
bash "$D/lean.sh" -R "$D/.local" "$D/.local/Audit.lean" > "$D/.local/axioms.log"
python3 "$D/audit.py" NormWires "$D/.local/axioms.log"
sha256sum "$D.lean" "$D"/*.lean > "$D/.local/sources.sha256"
