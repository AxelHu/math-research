<!-- 350 combinatorics -->
# Symmetric statistics of LLT inversions and matroid quotients

[PDF, 21 pages](paper.pdf) · [TeX](paper.tex) · [Sections](matroid-tests/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/MatroidTestsOrder.lean)

Which statistics of pairwise inversions preserve symmetry on every tuple
of skew diagrams? For matroid spanning statistics the answer is precisely
the quotients of the graphic matroid. These also give Schur positivity.
Single boxes and two letters detect the weak order at fixed rank.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

[Build and replay](../../standalone/llt-graphs/) · [Finite checks](../../standalone/llt-graphs/examples/)

| Result | Selected declarations in CommutingLifts.MatroidTests |
| --- | --- |
| Symmetry, Schur positivity and comparison for matroid transforms | [OnPairs.universal_symmetry, OnPairs.universal_positivity, Graphic.universal_weak](../../standalone/llt-graphs/checks/mt-order-axioms.lean) |
| Mixed differences and transversal independence | [Groups.criterion](../../standalone/llt-graphs/checks/mt-rookcube-axioms.lean) |
| Upper tails under rank bounds on all transversals | [Placed.upper_pos, Placed.upper_compare](../../standalone/llt-graphs/checks/mt-tails-axioms.lean) |
| Divided criterion for forests | [Groups.forest_test](../../standalone/llt-graphs/checks/mt-powers-axioms.lean) |

The relative amplitude bound using only distinguishing transversals,
the general Leray criterion and the geometric discussion have manuscript
proofs. The finite checks are supplementary.
