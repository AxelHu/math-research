<!-- 367 algebra -->
# Two open paths in matrix-power quotients and balanced fusion

[PDF, 11 pages](paper.pdf) · [TeX](paper.tex) · [Sections](double-pass/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/DoublePassRuns.lean)

For the quotient by entries of a matrix power, a two-slot calculation
gives weight multiplicities whenever every prefix sum is at most two.
Alternating chains measure a discrepancy before symmetrization. The
application to balanced fusion is in the stable range.

See [the equal-height block argument](../tied-blocks/) for arbitrary gaps.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean constructs the two-slot quotient, proves the kernel, transport
and lifting statements, and derives the dimension and cancellation
formulas with the initial table and three stability conditions. The
color model, boundary transitions, matrix comparison and fusion
application are paper arguments.

[Build and replay](../../standalone/llt-graphs/) · 21 modules in the lists below · 48 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [tw-count](../../standalone/llt-graphs/checks/tw-count-axioms.lean) | [List](../../standalone/llt-graphs/evidence/tw-count-modules.list) | `Board.plane_flip`, `Board.symmetric`, `State.boundary` |
| [tw-map](../../standalone/llt-graphs/checks/tw-map-axioms.lean) | [List](../../standalone/llt-graphs/evidence/tw-map-modules.list) | `commuteAt`, `Board.tail_kernel`, `Board.alt_rep` |
| [tw-pres](../../standalone/llt-graphs/checks/tw-pres-axioms.lean) | [List](../../standalone/llt-graphs/evidence/tw-pres-modules.list) | `Board.replacement`, `Board.lift_bound`, `Board.preserve` |
| [tw-shift](../../standalone/llt-graphs/checks/tw-shift-axioms.lean) | [List](../../standalone/llt-graphs/evidence/tw-shift-modules.list) | `Board.adjust`, `Board.onto`, `Board.correction` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
OPENBLAS_NUM_THREADS=1 python3 examples/double_pass.py
~~~

Requires NumPy. The script checks the two-operator transitions independently.
