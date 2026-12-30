<!-- 352 algebra -->
# A positive rule for graded Littlewood–Richardson coefficients in two-factor fusion

[PDF, 21 pages](paper.pdf) · [TeX](paper.tex) · [Sections](fusion-characters/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/FusionCharactersMinimum.lean)

Each ordinary Littlewood–Richardson tableau contributes one monomial to
the graded multiplicity. Its degree is the minimum cost of a directed
forest. The same rule works for unequal and unbalanced factors.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean checks the strip switches and the tableau bijection for shortened
constraints. From shortest path distances it proves the deletion rule
with terminal predicates and both bounds on the optimum along a complete
elimination trace. Passing from the original grid to that metric, identifying
the associated graded spaces, and the toric degeneration and reciprocity
arguments have manuscript proofs. The scope differs from that of the
[balanced filtration theorem](../fusion/).

[Build and replay](../../standalone/llt-graphs/) · 24 modules in the lists below · 44 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [fc-shuffle](../../standalone/llt-graphs/checks/fc-shuffle-axioms.lean) | [List](../../standalone/llt-graphs/evidence/fc-shuffle-modules.list) | `ballot_move`, `Exchange.equivalence`, `shuffle` |
| [fc-heights](../../standalone/llt-graphs/checks/fc-heights-axioms.lean) | [List](../../standalone/llt-graphs/evidence/fc-heights-modules.list) | `interleavedLR`, `heightsLR`, `Heights.rooted` |
| [fc-delete](../../standalone/llt-graphs/checks/fc-delete-axioms.lean) | [List](../../standalone/llt-graphs/evidence/fc-delete-modules.list) | `Network.deletion`, `Network.min_out`, `Network.restore_cost` |
| [fc-forestrec](../../standalone/llt-graphs/checks/fc-forestrec-axioms.lean) | [List](../../standalone/llt-graphs/evidence/fc-forestrec-modules.list) | `Forest.Trace.budget`, `Network.trace_insert`, `Forest.Trace.minimum` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.

## Examples

From the [Lean project](../../standalone/llt-graphs/), run

~~~sh
python3 examples/fusion_characters.py 12 6
python3 examples/fusion_forest.py 11 5
~~~

The second command requires NetworkX (tested with 3.6.1). Use `8 4` with either command for a shorter run.
