<!-- 363 algebra -->
# Propagation through unit cuts in the balanced fusion problem

[PDF, 16 pages](paper.pdf) · [TeX](paper.tex) · [Sections](unit-cuts/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/UnitCutsProduct.lean)

A cut carrying one unit across a gap of at least two allows transfer
by Jordan strings. Tests using one string at each end give a local
criterion for propagation through arbitrarily many pieces.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean covers the shared colors, array tests, prime supports, leading
reduction, quadratic remainders, recovery of integer counts and the
matrix product given the inverse matrix. The module and cohomology
arguments, first Tor, power series division, local bases and global
assembly are paper proofs.

[Build and replay](../../standalone/llt-graphs/) · 9 modules in the lists below · 26 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [uc-artin](../../standalone/llt-graphs/checks/uc-artin-axioms.lean) | [List](../../standalone/llt-graphs/evidence/uc-artin-modules.list) | `Contacts.classify`, `Quadratic.determinant`, `Quadratic.survives_initial` |
| [uc-grid](../../standalone/llt-graphs/checks/uc-grid-axioms.lean) | [List](../../standalone/llt-graphs/evidence/uc-grid-modules.list) | `Colors.adjacent`, `Grid.intersection`, `Grid.reduce` |
| [uc-readout](../../standalone/llt-graphs/checks/uc-readout-axioms.lean) | [List](../../standalone/llt-graphs/evidence/uc-readout-modules.list) | `Readout.start`, `Readout.separate`, `Readout.sandwich` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/unit_cuts.py
~~~
