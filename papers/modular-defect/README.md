<!-- 348 combinatorics -->
# A Schur-positive defect in the LLT modular law

[PDF, 15 pages](paper.pdf) · [TeX](paper.tex) · [Sections](modular-defect/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/ModularDefectMelting.lean)

Dropping one neighbourhood condition from the modular law produces a
difference divisible by $(q-1)^2$ with Schur-positive quotient. The same
phenomenon compares the indegree-weighted descent formula to the actual
LLT polynomial. Equality for an ordered graph is characterized by its
components. This question about one graph differs from the requirement
in [paper 347](../common-graphs/) that a formula work for all set partitions.

## Verification

[Build and replay](../../standalone/llt-graphs/) · [Theorem checks](../../standalone/llt-graphs/checks/md-exact-axioms.lean)

The Lean 4.37.1 development proves the local and global inequalities for
single boxes, the specializations of their quotients at one, strictness
and the equality classification. Its proof uses interpolation, linear
algebra and standard tableaux. The determinant argument, coloured
cumulants, rectangles and higher differences have manuscript proofs.
See also [pairwise reconstruction](../../publications/2612.09835/).
