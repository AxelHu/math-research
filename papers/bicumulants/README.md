<!-- 349 combinatorics -->
# Schur positivity and support of Macdonald cumulants on rows and columns

[PDF, 24 pages](paper.pdf) · [TeX](paper.tex) · [Sections](bicumulants/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/BicumulantsStatement.lean)

Color the rows and columns of a Ferrers diagram independently and take a cumulant
in both directions. The two-variable normalization has nonnegative Schur coefficients.
Repeated rows and columns yield additional divisors. The paper also determines
which Schur functions occur and gives a tiling expansion.

Sponsored by Axel Hu. Research, writing and Lean formalization by OpenAI Codex.

## Verification

[Build and replay](../../standalone/llt-graphs/) · [Main statement checks](../../standalone/llt-graphs/checks/bi-main-axioms.lean)

In the namespace `CommutingLifts.Bicumulants`, the theorems
`Painted.simultaneous` and `Painted.ordinary` establish positivity and
divisibility in finite alphabets using the Frobenius polynomial of the apolar
representation. The dimension theorem for one diagram is the explicit input
`FactorialInput`. The identification with the classical modified Macdonald
polynomial invokes Haiman's result in the paper.

The classification of support, sharpness and extensions involving rectangular
tilings, hooks and rank filtrations have manuscript proofs. The
[finite checks](../../standalone/llt-graphs/examples/) give additional examples.
