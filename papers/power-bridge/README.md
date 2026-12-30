<!-- 369 algebra -->
# Triangular matrix powers and balanced fusion through width 2r+1

[PDF, 13 pages](paper.pdf) · [TeX](paper.tex) · [Sections](power-bridge/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/PowerBridgeIntersection.lean)

The entry scheme of the rth power of a strictly upper triangular
matrix is Cohen–Macaulay through size 2r+1. A complex on subsets
of the common eigenlines and a principal intersection for one
additional position give flatness and the stated range of the
truncated Weyl module conjecture in type A.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean checks the subset complex and homotopy, divided differences,
the diagonal contraction and the polynomial intersection for general
rectangular arrays in Proposition 10.1. The lattice descent, filtration,
acyclicity, flag geometry and fusion theorem use the paper.

[Build and replay](../../standalone/llt-graphs/) · 12 modules in the lists below · 42 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [qm-corner](../../standalone/llt-graphs/checks/qm-corner-axioms.lean) | [List](../../standalone/llt-graphs/evidence/qm-corner-modules.list) | `Shift.leading`, `Charts.inject`, `Charts.intersection` |
| [qm-lines](../../standalone/llt-graphs/checks/qm-lines-axioms.lean) | [List](../../standalone/llt-graphs/evidence/qm-lines-modules.list) | `Lines.gap_zero`, `Lines.annihilates`, `Flags.two_wedges` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/power_bridge.py
~~~
