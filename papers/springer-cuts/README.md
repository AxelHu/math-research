<!-- 362 algebra -->
# A Springer quotient and cut formulas for truncated Weyl modules

[PDF, 12 pages](paper.pdf) · [TeX](paper.tex) · [Sections](springer-cuts/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/SpringerCutsSwaps.lean)

A quotient by entries of a matrix power models Schur multiplicities.
The partial sums control factorization, gap stability, the formula
for binary cuts and a flatness criterion.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean treats the shear and selector identities, packing and shortening,
the string bijection and the prefix-loss inequalities. The Springer
comparison, deformation, global elimination and passage to normalized
LLT polynomials are paper proofs.

[Build and replay](../../standalone/llt-graphs/) · 9 modules in the lists below · 29 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [sp-packing](../../standalone/llt-graphs/checks/sp-packing-axioms.lean) | [List](../../standalone/llt-graphs/evidence/sp-packing-modules.list) | `Packed.unique`, `Atoms.pack_expand`, `Atoms.stringsEquiv` |
| [sp-prefix](../../standalone/llt-graphs/checks/sp-prefix-axioms.lean) | [List](../../standalone/llt-graphs/evidence/sp-prefix-modules.list) | `Prefix.diff`, `Prefix.point`, `Prefix.tied` |
| [sp-select](../../standalone/llt-graphs/checks/sp-select-axioms.lean) | [List](../../standalone/llt-graphs/evidence/sp-select-modules.list) | `Shear.cancel`, `Shear.move`, `Shear.no_mark` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/springer_cuts.py 10 6 15
~~~
