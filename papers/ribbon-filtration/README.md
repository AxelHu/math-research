<!-- 385 algebra -->
# The LLT filtration of a ribbon square and divisors of cumulants

[PDF, 11 pages](paper.pdf) · [TeX](paper.tex) · [Sections](ribbon-filtration/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/RibbonFiltrationDiagram.lean)

For two copies of a ribbon, derivatives in the row variables
describe the normalized LLT filtration. The degree controls
interchange, even in multiplicity spaces. The paper applies this
to root of unity evaluations and divisors of colored cumulants.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

The formalization realizes the image of row invariants under column
alternation in characteristic zero. On the tensor square it proves
exhaustion, stability and the sign on every graded piece over
an infinite field. The positive index k + 1 in `diagramJets` denotes
the paper's degree k. The identification with the LLT filtration
and the consequences for cumulants use the paper.

[Build and replay](../../standalone/llt-graphs/) · 8 modules in the lists below · 15 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [rf-swap](../../standalone/llt-graphs/checks/rf-swap-axioms.lean) | [List](../../standalone/llt-graphs/evidence/rf-swap-modules.list) | `CommutingLifts.RibbonFiltration.fiber_divisibility`, `CommutingLifts.RibbonFiltration.row_sum_mem`, `CommutingLifts.RibbonFiltration.diagram_sign` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/ribbon_jets.py
~~~

Small exact calculations with the diagonal filtration.
