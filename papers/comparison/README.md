<!-- 382 algebra -->
# Character degrees and class sizes over local rings of residue characteristic two

[PDF, 21 pages](paper.pdf) · [TeX](paper.tex) · [Sections](comparison/) · [Lean](../../standalone/commuting-matrices/formal/CommutingLifts/JordanBoundary.lean)

For largest part r and absolute ramification index e with
2e ≥ r − 1 in residue characteristic two, the equal and mixed
characteristic groups have matching character degrees and class
sizes. The [companion on representation degrees](supplement/)
includes the length-three proof and results in other characteristics.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

The formal statements cover the tensor and directional identities,
second Witt coordinate, factors in the multiplier, character extension
at a square-zero Jordan operator and the displacement formulas.
Frobenius injectivity is used over a reduced ring. The passage to the
two group comparisons and the centralizer distributions uses the papers.

[Build and replay](../../standalone/commuting-matrices/) · 28 modules in the lists below · 36 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [stabilizers](../../standalone/commuting-matrices/checks/stabilizers-axioms.lean) | [List](../../standalone/commuting-matrices/evidence/stabilizers-modules.list) | `Multiplier.compare_factors`, `WittCoordinates.compare`, `WittCoordinates.extend_jordan` |
| [comparison](../../standalone/commuting-matrices/checks/comparison-axioms.lean) | [List](../../standalone/commuting-matrices/evidence/comparison-modules.list) | `WittCoordinates.exchange`, `WittCoordinates.displacement`, `WittCoordinates.xi_jordan` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.
