<!-- 383 algebra -->
# Interpolation on plane polygraphs and the three-matrix theorem over rings

[PDF, 20 pages](paper.pdf) · [TeX](paper.tex) · [Sections](incidence/) · [Lean](../../standalone/commuting-matrices/formal/CommutingLifts/CommutingTriple.lean)

A triangular basis for plane interpolation gives divisibility on
the original graph and a determinantal theorem over commutative
rings. In particular, three commuting n by n matrices over a field
generate an algebra of dimension at most n.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

The Lean project proves the interpolation input for the matrix
argument, `Plane.triple`, the bound for the generated algebra and
membership in the commutator ideal. It also handles arbitrary linear
observations. The geometric interpretation and the claims about
symbolic powers and Haiman ideals use the paper.

[Build and replay](../../standalone/commuting-matrices/) · 38 modules in the lists below · 46 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [incidence](../../standalone/commuting-matrices/checks/incidence-axioms.lean) | [List](../../standalone/commuting-matrices/evidence/incidence-modules.list) | `Plane.graph_power`, `Plane.triple`, `Plane.algebra_minors`, `Plane.dimension`, `Plane.commutator_ideal` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.
