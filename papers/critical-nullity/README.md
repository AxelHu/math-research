<!-- 308 geometry -->
# Volume at the critical dimension for products with conformal sets

AxelHu, with Codex · Preprint 308 · [Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/CriticalNullity.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Take the intrinsic image $X$ of an analytic conformal attractor that has no common straightening to similarities. Overlaps are allowed. Suppose $0<s=\dim_H X<k$, where $k$ is the dimension of the intrinsic span. For target space $\mathbb R^D$ put $t=D-s\ge0$.

## Results

For a compact family of continuous maps on $X$ that are differentiable relative to $X$, let $N_n$ count the balls of radius $2^{-n}$ needed to cover the family in the uniform metric. Positive volume of the union of the images implies

$$
  \sup_{L\ge0} \limsup_{n\to\infty} \sum_{i=0}^L \frac{2^{t(n+i)}}{N_{n+i}} < \infty .
$$

The length of the window is fixed before taking the limit. For a family that is $\alpha$-Hölder in a metric parameter one can use the covering numbers of the parameter set with $t$ replaced by $\alpha t$. In particular a countable union of sets of finite upper $\alpha t$-dimensional box content yields a null image.

For families of finite $t$-dimensional Hausdorff measure, positive volume forces Ahlfors regularity of $X$. The images of all pairs where the derivative in the first variable has rank at most $s$ have zero volume. A positive part of the family satisfies an exponential moment estimate for sums of local masses. In the case of addition in the intrinsic space, the estimate is uniform in the centre on a positive part of the second set.

Section 6 gives an example in which the local test works although the normalized covering numbers tend to infinity on every relatively open piece. The general question for a second set of finite complementary Hausdorff measure remains open here.

The prescribed copies use the uniform local limit in [Preprint 292](../derivative-decay/paper.pdf). For a comparison at the level of dimension alone see [Preprint 296](../critical-partners/paper.pdf).

## Verification

The Lean 4.29.0 library `CriticalNullity` consists of 13 modules including the root. The statements file instantiates selected results. The audit checks every declaration.

- `strict_rank` proves the radial divergence step from the tested integral bound, including the logarithmic endpoint. The averaged difference kernel and its lower comparison are derived in the paper.
- `column_energy`, `Row.exponential` and `Grid.exponential` give the finite transverse refinement and conditional estimate for arbitrary leaf weights. This part starts with finite partitions and column potential inequalities.
- `continuous_average` and `transfer_average` use weak convergence of actual probability measures on a compact metric space. The other coordinate records total mass. This gives the uniform estimate over families of local models, even when mass tends to zero.
- `Atlas.exponential` and `Atlas.obstruction` take normalized laws of evaluations on enlarged pieces, bounded overlap in total mass, kernel comparisons and bounds at all positive-mass limits. They give the exponential estimate and the covering test for Borel covers of the parameter probability space. `Anchors.comparison` gives the pointwise version under the corresponding density comparison.
- `LateBound.sparse` proves zero upper Banach density of levels where the reciprocal cost is bounded below. `LateBound.harmonic_obstruction` excludes arbitrarily late repetitions of arbitrarily long initial segments of a harmonic lower bound.

The regularity argument, insertion of conformal copies, passage to the limiting convolutions, derivation of the potential bounds, construction of the pieces and the examples remain paper proofs.

From the repository root, run

```sh
lake build CriticalNullity
lake env lean -t0 -DwarningAsError=true papers/critical-nullity/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/critical-nullity/Audit.lean
lake env leanchecker -v CriticalNullity
lake env leanchecker -v --fresh CriticalNullity
```

Run pdfLaTeX three times in the paper directory to resolve cross-references.
