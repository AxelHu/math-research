<!-- 368 algebra -->
# Balanced fusion through two crossings with arbitrary gaps

[PDF, 16 pages](paper.pdf) · [TeX](paper.tex) · [Sections](tied-blocks/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/TiedBlocksLong.lean)

The graded balanced fusion comparison holds for type A Schur
components with all prefix discrepancies at most two, with no
regularity restriction on either partition. Transitions for blocks
of equal heights use a flag for a one-variable companion operator.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean treats series division, the lattice and band ranks, the companion
and its flag, the corner and two-division formulas, compressed ranks
and the long-block calculation. Diagonal purity, translation to the
actual transfer and the component theorem use the arguments in the text.

[Build and replay](../../standalone/llt-graphs/) · 16 modules in the lists below · 32 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [tb-flag](../../standalone/llt-graphs/checks/tb-flag-axioms.lean) | [List](../../standalone/llt-graphs/evidence/tb-flag-modules.list) | `shift_skip`, `Pair.eps_ker`, `Pair.one_rank` |
| [tb-rest](../../standalone/llt-graphs/checks/tb-rest-axioms.lean) | [List](../../standalone/llt-graphs/evidence/tb-rest-modules.list) | `Pair.nil_iff`, `Pair.saturated`, `linear_faithful` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
OPENBLAS_NUM_THREADS=1 python3 examples/tied_blocks.py
python3 examples/tied_weights.py
~~~

The first comparison requires NumPy.
