<!-- 347 combinatorics -->
# Common graph expansions of LLT polynomials

[PDF, 11 pages](paper.pdf) · [TeX](paper.tex) · [Sections](common-graphs/) · [Lean](../../standalone/llt-graphs/formal/CommutingLifts/CommonGraphsTwoRows.lean)

Can one family of graphs realize a prescribed Schur coefficient for every
partition of the diagrams at once? Section 1 answers Dołęga and Kowalski's
[Problem 36](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v29i4p5/pdf/#page=28)
in the negative. Six coincident boxes and the shape (3,3) suffice, even with
nonnegative real weights. For two rows on coincident boxes the exact threshold
is a second row of length two.

Section 5 distinguishes failure of a particular descent formula on four
boxes from impossibility of every common expansion on six. It explains why
the simultaneous assertion of Theorem 38 as printed fails. The obstruction
is consistent with [Schur positivity of the cumulants](../../publications/2612.09825/).

## Verification

[Build and replay](../../standalone/llt-graphs/) · [Theorem checks](../../standalone/llt-graphs/checks/TwoRow.lean)

The Lean 4.37.1 proof covers the six-box obstruction, the full two-row
classification for coincident single boxes and the universal positive
two-row range for arbitrary single boxes. It derives the needed rigidity
moments directly. The statements on transposition, hooks and near-hooks
outside this range, the full unlabelled distribution and the simultaneous
descent classification have manuscript proofs.
