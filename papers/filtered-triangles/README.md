<!-- 384 algebra -->
# Triangle tests and common graph expansions for LLT polynomials

[PDF, 10 pages](paper.pdf) · [TeX](paper.tex) · [Sections](filtered-triangles/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/FilteredTrianglesLift.lean)

Compatibility of all pair filtrations reduces to compatibility
on individual triangles. This gives a graph expansion when the pairs
with more than one degree form a triangle-free graph. The paper
also gives a reduction to subquotients and a numerical construction
for a triangle with one narrow range.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

Lean proves the local divisibility and lifting statements for
moving factors with pairwise relatively prime nonzero constant terms
in a multivariate truncated polynomial ring, including zero powers.
The passage through height two, the adapted basis theorem and
the LLT applications use the paper.

[Build and replay](../../standalone/llt-graphs/) · 3 modules in the lists below · 7 axiom queries

| Check file | Replay | Selected declarations |
| --- | --- | --- |
| [ft-local](../../standalone/llt-graphs/checks/ft-local-axioms.lean) | [List](../../standalone/llt-graphs/evidence/ft-local-modules.list) | `CommutingLifts.FilteredTriangles.mem_origin_power`, `CommutingLifts.FilteredTriangles.product_dvd_of_dvd`, `CommutingLifts.FilteredTriangles.lift_powers` |

The checks print theorem statements and their axiom dependencies. Hypotheses
are part of the statements. The axiom lists alone do not record them.
