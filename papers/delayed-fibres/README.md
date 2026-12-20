<!-- 250 geometry -->
# A power saving for the entropy of delayed binary fibres

Preprint #250 studies binary digit pairs with the same exact scalar observation. The [manuscript](paper.tex) and [PDF](paper.pdf) give three results.

- **Theorem 1** bounds the logarithm of the maximum fibre size per digit by `C L^(-c)`. Here `L` is the number of recent gaps satisfying equation (2). The base is any integer at least five. The coefficients in the delayed product may have either sign and belong to a fixed finite set of nonzero rationals. Each factor must be nonzero. The delays need no divisibility relation.
- **Corollary 2** extends the bound to all lengths between successive delays and to observations known only within a fixed multiple of the observation scale.
- **Corollary 3** applies to the three-map set from [Preprint #234](../no-single-window/README.md). A fixed positive amount of terminal entropy per digit requires at least `c₁ j^c` rows for some positive exponent. This applies to all exact histories, including those with carries and cancellations. The upper bound in [Preprint #248](../early-saturation/README.md) is much larger. The comparison of first hitting times needed to decide whether one window achieves both endpoints remains open here.

## Proof outline

A last interval of scales with little loss of conditional entropy would give nearly maximal local entropy on translates of certain families of subsets of a tree. The colouring in Section 4 allows a single chain rule to control many such translates. Sections 5–7 compare a sum on one face with coupled sums on two faces. Two changes of conditioning retain the first sum and allow independent copies to be drawn. Their total entropy would then be too small for the digit estimate in Section 2.

## Verification

The [reader statements](Statement.lean) and [axiom audit](Audit.lean) import [DelayedFibres](../../formal/DelayedFibres.lean). Its nine modules reuse the finite probability theory in `PadicOverlap`, `DiagonalOverlap` and `DiagonalDimension`. The Lean entropy definitions use natural logarithms. The information inequalities below are homogeneous in the choice of logarithm.

| Module | Finite statement |
| --- | --- |
| [Conditioned](../../formal/DelayedFibres/Conditioned.lean) | A joint law given by resampling at a fixed observed value, its marginals, and its conditional entropy |
| [Anchor](../../formal/DelayedFibres/Anchor.lean) | Lemma 7 for an injective additive map, with an arbitrary prior observation |
| [Repetition](../../formal/DelayedFibres/Repetition.lean) | The product law on a conditioned fibre and entropy of the sum of any number of copies |
| [Split](../../formal/DelayedFibres/Split.lean) | The entropy cost of the second conditioning variable and the information it reveals about the original sum |
| [Noise](../../formal/DelayedFibres/Noise.lean) | The cost of retaining only a sum under two one-sided entropy assumptions, and the subtraction of the two noise variables |
| [Processing](../../formal/DelayedFibres/Processing.lean) | Data processing under independent randomization with a coarser observation given |
| [Recovery](../../formal/DelayedFibres/Recovery.lean) | Recovery of the weighted pair from the two noisy sums with coefficients depending on the background |
| [Colours](../../formal/DelayedFibres/Colours.lean) | Equality of counts at every level from rank and parity, followed by separation by the first two moments under the nearest-code hypotheses |
| [Histories](../../formal/DelayedFibres/Histories.lean) | Exact transitions for an arbitrary finite alphabet and counts of terminal states and visible scalars under a uniform one-row bound |

The digit gain, block reduction, geometry of the tree embedding, local entropy estimates, asymptotic choices and full theorems are paper proofs. The code supplies checks on finite arguments within those proofs.

## Reproduction

With the library registered in the main repository, run these commands from its root with Lean and Mathlib v4.29.0.

```sh
lake build DelayedFibres
lake env lean -t0 -DwarningAsError=true papers/delayed-fibres/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/delayed-fibres/Audit.lean
lake env leanchecker -v DelayedFibres
lake env leanchecker -v --fresh DelayedFibres
python3 -B papers/delayed-fibres/checks/fibres.py
```

The [finite regressions](checks/fibres.py) use Python 3.10 or later and the standard library. They check exact tree colours, scalar decompositions with gaps and signed coefficients, and small history sets. They also test finite entropy inequalities numerically on reproducible weighted samples.

Run `pdflatex -halt-on-error paper.tex` in this directory until all cross-references stabilize.
