<!-- 386 algebra -->
# A smoothness criterion for commuting triples and points on threefolds

[PDF, 15 pages](paper.pdf) · [TeX](paper.tex) · [Sections](smooth/) · [Lean](../../standalone/commuting-matrices/formal/CommutingLifts/SmoothLocusCut.lean)

The minimum tangent dimension characterizes smooth points for
commuting triples and length n quotients on smooth threefolds.
The proof uses a presentation by matrix arcs in one direction and
an estimate from the simultaneous action on two end spaces in the other.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean proves the two-end estimate of Section 8 over any field.
It starts from three commuting endomorphisms and the specified
space of admissible variations. It constructs the two end actions,
the motions and the differential. Nilpotence is unnecessary here.
The geometric arguments and the smoothness criterion use the paper.

[Build and replay](../../standalone/commuting-matrices/) · 11 modules in the lists below · 14 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [two-ends](../../standalone/commuting-matrices/checks/two-ends-axioms.lean) | [List](../../standalone/commuting-matrices/evidence/two-ends-modules.list) | `CommutingLifts.SmoothLocus.transfer_iff`, `CommutingLifts.SmoothLocus.record_dimension`, `CommutingLifts.SmoothLocus.two_end_cut` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.
