<!-- 249 geometry -->
# Exact overlaps for quasi-Bernoulli sources

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/DependentOverlaps.lean) · [Statements](Statement.lean)

See [Chapter 3](https://hexagonmath.org/pdf/2612.06322v1#page=66) of the [unified monograph](../../monographs/exact-overlaps/README.md) for the analytic argument for dependent sources.

Revision 2, December 2026. For a fully supported stationary quasi-Bernoulli law, merge spellings of the same exact product and take the entropy rate of these products under the actual source. No quantitative separation of distinct maps is required.

* For real analytic contractions of the unit interval with nowhere vanishing derivatives and no common fixed point, the dimension is the product entropy rate divided by the Lyapunov exponent, capped at one.
* For holomorphic injections taking a plane domain compactly into itself, a nonreal periodic multiplier gives a cap of two. With all multipliers real and no common fixed point, the cap is one except for the simultaneous real homothety case spanning the plane in a common coordinate. Use invariant quotients there.
* For similarities of Euclidean space the minimum runs over invariant subspaces. The hypothesis in this version is zero entropy rate of the orthogonal products. It holds for every planar system, including reflections. The example at the end explains a difficulty with dropping the hypothesis in larger ambient spaces.

The proofs keep the dependent source in the information sum and use independent resampling for separate tests. The nonlinear argument treats an entire tree by one observation. The similarity argument uses a second moment for delayed observations.

See also [real periodic multipliers](../real-multipliers/), [the holomorphic argument](../holomorphic-overlaps/) and [low-order dimensions](../weighted-spectrum/).

## Verification

The [Lean development](../../formal/DependentOverlaps/) proves the finite random reveal estimate of Section 3, including the direct exponent and its word version. It starts from a nonnegative probability table, a lower bound on each one-coordinate conditional law, and a product test on every section after fixing the other coordinates. If the lower bound is δ times the reference law and the product bound on s coordinates is 2^(−γs), put a = −log₂(1−δ+δ·2^(−γ)) and B = log₂ of the alphabet size. The probability of the event on N slots is at most 2^(−a exp(−B/a) N). The word version derives δ = C^(−4) from the two-sided quasi-Bernoulli inequalities, including finite mixtures of external contexts.

The geometric and asymptotic dimension arguments remain paper proofs. The formal statements do not assume the dimension conclusions.

From the repository root, run

```sh
lake build DependentOverlaps
lake env lean papers/dependent-overlaps/Statement.lean
lake env lean papers/dependent-overlaps/Audit.lean
```

Compile `paper.tex` with pdfLaTeX from this directory, rerunning for cross-references.
