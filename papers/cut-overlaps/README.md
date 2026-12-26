<!-- 270 geometry -->
# Exact overlaps with infinite past–future information

AxelHu, with Codex · Preprint 270 · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/CutOverlaps.lean) · [Proof guide](Coverage.md) · [Statements](Statement.lean) · [Real interval check](Line.lean) · [Plane check](Domain.lean) · [Similarities](Similarity.lean) · [Common states](Compatibility.lean) · [Equality](Boundary.lean) · [Bridges](Bridges.lean) · [Exchanges](Exchanges.lean) · [Packets](Packets.lean) · [Atlas](Atlas.lean) · [Survey](Survey.lean) · [Coast](Coast.lean) · [Chain](Chain.lean) · [Smoothing](Smoothing.lean) · [Companion](Companion.lean) · [Comparison](Comparison.lean) · [Bands](Bands.lean) · [Speeds](Speeds.lean) · [Attractors](Attractors.lean) · [Conformal systems](Conformal.lean) · [Audit](Audit.lean)

See [Chapter 2](https://hexagonmath.org/pdf/2612.06322v1#page=19) of the [unified monograph](../../monographs/exact-overlaps/README.md) for the cut estimates.

## The cut assumption

Let $p$ be a stationary law on a finite alphabet, with every symbol of positive probability. At a cut let $p^-$ and $p^+$ be its two marginals. Assume $p^-\otimes p^+\ll p$. This direction of absolute continuity forces equivalence, full support on finite words and ergodicity under every positive power of the shift. It still permits infinite information between the two halves.

For the first $n$ symbols let $P_n$ be the exact composition of their maps, outermost first. The entropy rate $R$ uses the law of $P_n$, adding the probabilities of all spellings of one map. Write $\chi$ for the Lyapunov exponent, in the same logarithmic base.

* On the real interval, for analytic contractions with nowhere zero derivative and no common fixed point, the dimension is $\min(1,R/\chi)$. On a plane domain under the compact inclusion in Theorem 1.1, a nonreal periodic multiplier gives the cap two. For all real multipliers the cap is one except for a simultaneous reduction to real homotheties spanning the plane.
* For similarities with zero entropy rate of the orthogonal products, Theorem 1.2 gives the minimum of $\dim V+R_V/\chi$ over common invariant subspaces. Here $R_V$ uses the induced exact maps on the quotient by $V$. The proof gives the affine cases of Theorem 1.1 without approximating the rotation law on its compact group. For arbitrary rotations on the affine span see [Preprint 251](../dependent-rotations/paper.pdf).
* Section 8 gives a nonlinear example with infinite information between the past and the coded future and a strictly positive entropy loss at exact relations.

The main estimates use a single exceptional set for many resampling lengths and control both ends of a word when summing over refinements. The event tested by Lemma 3.1 is a subset of the specified finite word space. Conditioning on additional symbols outside that space is a different experiment.

## Attractors without a prescribed law

[Attractors.lean](Attractors.lean) checks the original hypotheses of the interval and plane set theorems in [246](../distinct-pressure/) and [256](../holomorphic-pressure/). Equal maps are counted once at each length. In the planar homothety case the proof covers all stationary ergodic laws in the variational formula, including those on proper subalphabets. The [seven-map example](../../formal/CutOverlaps/SevenExample.lean) shows that even a free semigroup can have a pressure zero strictly above the dimension. See the [proof guide](Coverage.md) for the block argument and the exact scopes.

## Verification

For the real interval, [Line.lean](Line.lean) checks the full stationary formula from the maps on $[0,1]$, no common fixed point, and the raw two-sided probability, stationarity, cut and positivity assumptions. See [StepInterval](../../formal/CutOverlaps/StepInterval.lean). For independent letters the [probability vector version](../../formal/CutOverlaps/IidVector.lean) proves uniqueness and existence of the invariant probability and writes both the sum over spellings and the derivative integral explicitly.

In the absence of a common chart, a pair of equally long words differing by one adjacent exchange has uniformly bi-Lipschitz differences of log derivatives after every common outer product. This gives the entropy experiment. In the other direction, the periodic criterion can use pairs of coincident normalized readings arbitrarily far out in each family. Their common value may depend on the pair. See the [proof guide](Coverage.md) for these results, the first-return argument and the separate similarity case with a common fixed point.

For the plane, [Domain.lean](Domain.lean) starts from holomorphic injections on a connected open set with relatively compact images. It checks the real multiplier criterion and the dimension formula in all three geometric cases. In homothetic coordinates the minimum runs over real subspaces and uses exact equality of induced maps on the quotient. See [StepDomain](../../formal/CutOverlaps/StepDomain.lean).

For similarities in any finite dimension, [Similarity.lean](Similarity.lean) checks Theorem 1.2 and [Theorem 1.3.1 of the monograph](../../monographs/exact-overlaps/#similarities). The minimum is attained for the original measure and for every invariant projection. Almost every conditional measure on the fibres of each fixed projection has dimension equal to the drop in dimension. The monograph takes the affine span of the full attractor as its ambient space. In these coordinates [the complete proof](Coverage.md#arbitrary-rotation-entropy) works at any rotation entropy rate. The zero-rate proof also works in a larger ambient space. Its rate hypothesis holds automatically in dimensions at most two, including systems with reflections.

[Compatibility.lean](Compatibility.lean) starts instead with the law $p$ absolutely continuous with respect to the product $q$ of its two half-line marginals. Theorems 1.3.2–1.3.4 of the [monograph](../../monographs/exact-overlaps/#common-states) give the dimension formula with state-dependent kernels, the sharp cost of a single kernel and a weak second-moment threshold. The [proof guide](Coverage.md#quotients-at-a-reverse-cut) includes a route through the return-time argument and both families of examples.

[Atlas.lean](Atlas.lean) follows the holomorphic arguments in Chapter 5 and the density, derivative and coding results in Chapter 6. The [proof guide](Coverage.md#holomorphic-products-and-observations) gives the standing hypotheses used in the argument by contradiction.

[Survey.lean](Survey.lean) covers the remaining statements of Chapter 6. See the [guide to the estimates](Coverage.md#uniform-tests-in-chapter-6) for the domain of comparison and the choice of reference point.

[Coast.lean](Coast.lean) lists the eleven numbered results of Chapter 3, from the derivative obstruction to the [estimate for two histories](Coverage.md#two-histories-in-chapter-3).

[Chain.lean](Chain.lean) lists the fourteen numbered results of Chapter 4. The [guide to three scales](Coverage.md#three-scales-in-chapter-4) describes the choice of labels, subsequence and target weights.

[Smoothing.lean](Smoothing.lean) gives both lemmas of Appendix A in the monograph. The [proof guide](Coverage.md#polynomial-smoothing-in-appendix-a) describes the scope of the estimates and the uniformity in the target scale.

[Companion.lean](Companion.lean) covers the [two renewal examples](Coverage.md#renewal-and-copying), the pressure comparison, changes of law for arbitrary conditioning fields and analytic propagation estimates.

[Comparison.lean](Comparison.lean) starts from a [supplied comparison table](Coverage.md#two-histories-in-chapter-3) at a specified length. It also links the [Lie algebra identities](Coverage.md#polynomial-smoothing-in-appendix-a) and the inclusion relating the two rotation labels.

[Bands.lean](Bands.lean) gives the [bounded displacement estimate](Coverage.md#polynomial-smoothing-in-appendix-a) on arbitrary Borel inputs. It also gives a uniform result for tests of any bounded range of real polynomial orders on the output coset.

[Speeds.lean](Speeds.lean) gives a linear representation bound and a uniform mean-square estimate for real Hilbert space actions. It yields the [explicit exponent](Coverage.md#representation-speed-and-the-smoothing-radius) $2(n+4)(n+3)$ in dimension $n$ of the smoothing subgroup.

[Packets.lean](Packets.lean) gives the one-observation theorem and its combination with the exchange estimate. See [One observation](Coverage.md#one-observation) for the conditioning and the uniformity in the scale.

[Exchanges.lean](Exchanges.lean) links the common typical set, the ambient-space criteria, the full-support examples with a hidden state, the common deletion lemma and the exchange estimate. The [proof guide](Coverage.md#resampling-and-exchanges) explains why no comparison of word probabilities is needed.

[Bridges.lean](Bridges.lean) starts from a stationary law on a countable alphabet. It checks the two-ends theorem and the simultaneous forward and inverse rotation comparison, including the version conditioned on the full exterior. See [the proof guide](Coverage.md#conditioning-on-both-ends).

[Boundary.lean](Boundary.lean) gives the strict and attainable cases of the integer lower bound in §2.15. It includes two rigidity tests for the exact word relations and the positive finite intersections in the equality examples. See [the proof guide](Coverage.md#attaining-the-integer-bound).

For Möbius maps without a common fixed point on the sphere, see [Conformal.lean](Conformal.lean) and the [proof guide](Coverage.md#products-on-the-smallest-sphere). Theorems 1.4.1–1.4.3 of the monograph use the original maps, count the products on the smallest generalized sphere and include the variational and pressure formulas for orders between zero and one. [Theorem 1.4.4](Coverage.md#a-common-exterior-fixed-point) handles a common exterior fixed point by a prefix-code formula.

The guide links to the entries of these arguments. The root also collects special cases and auxiliary estimates. Use the repository's pinned Lean 4.29.0 environment. From the root run

~~~sh
lake build CutOverlaps
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Line.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Domain.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Similarity.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Compatibility.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Boundary.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Bridges.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Exchanges.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Packets.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Atlas.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Survey.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Coast.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Chain.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Smoothing.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Companion.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Comparison.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Bands.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Speeds.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Attractors.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Conformal.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/cut-overlaps/Audit.lean
LEAN_NUM_THREADS=1 lake env leanchecker -v CutOverlaps
lake env leanchecker -v --fresh CutOverlaps
~~~

The proof uses the geometric classification of [RealMultipliers](../../formal/RealMultipliers/FiniteCurve.lean), the section estimates of [HolomorphicOverlaps](../../formal/HolomorphicOverlaps/PlaneEstimate.lean), the linearization results of [AnalyticOverlaps](../../formal/AnalyticOverlaps/FieldSystemTubes.lean), [MobiusOverlaps](../../formal/MobiusOverlaps.lean) and the finite-fibre library in [DependentOverlaps](../../formal/DependentOverlaps.lean). The audit covers declarations in this library. For the article, run pdfLaTeX three times on `paper.tex` in this directory.
