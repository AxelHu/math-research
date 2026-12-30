#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
root="$(pwd)"
lib="$(cd ../comparison && pwd)"
export LEAN_PATH="$root/.build:$(cd "$lib" && lake env printenv LEAN_PATH)"
export LEAN_NUM_THREADS=2
mkdir -p .build
lean --version
python3 - <<'PY' > .build/modules.list
from pathlib import Path
from graphlib import TopologicalSorter
import re
sources = {'.'.join(f.relative_to('formal').with_suffix('').parts): f
           for f in sorted(Path('formal').rglob('*.lean'))}
order = TopologicalSorter()
for name, source in sources.items():
    imports = re.findall(r'^(?:public )?import ([\w.]+)', source.read_text(), re.M)
    order.add(name, *(i for i in imports if i in sources))
for mod in order.static_order():
    print(mod)
PY
while read -r mod; do
  path="$(tr . / <<< "$mod")"
  mkdir -p ".build/$(dirname "$path")"
  echo "Checking $mod"
  lean -j2 -DwarningAsError=true -R formal "formal/$path.lean" -o ".build/$path.olean"
done < .build/modules.list
lean -j2 -DwarningAsError=true Audit.lean | tee .build/axioms.log
python3 - <<'PY'
from pathlib import Path
import re
audit = Path('Audit.lean').read_text()
expected = re.findall(r'^#print axioms (\S+)', audit, re.M)
lines = Path('.build/axioms.log').read_text()
actual = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^]]*)\]|does not depend on any axioms)", lines)
assert len(actual) == len(expected) == len(set(expected)) and expected
for (decl, deps), name in zip(actual, expected):
    assert decl == name, decl
    assert not deps or set(re.split(r',\s*', deps)) <= {'propext', 'Quot.sound', 'Classical.choice'}, decl
print('Checked', len(actual), 'axiom reports.')
PY
# A root name already requests its descendants in Lean 4.37.1.
grep -Ev '^(OrderedStrategy|OrderedSquarefree)\.' .build/modules.list |
  xargs -r leanchecker -v > .build/replay.log
diff -u <(sort .build/modules.list) <(sed -n 's/^replaying //p' .build/replay.log | sort)
echo 'All extension modules replayed.'
