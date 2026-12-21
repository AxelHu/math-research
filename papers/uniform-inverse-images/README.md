<!-- 332 geometry -->
# Continuous occupation densities and uniform dimensions of inverse images

AxelHu, with Codex · Preprint 332 · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/UniformInverseImages.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For prevalent Hölder maps on a regular compact metric space, the positive set of the continuous occupation density carries a weakly continuous family of conditional measures. Over that open set, inverse-image dimensions are computed for every target subset at once. The zero-density fibres have upper box dimension zero. The paper distinguishes continuous and Hölder drifts in the fractional Brownian version.

## Lean coverage

The Lean library covers the near-hit count in Proposition 4.1, its simultaneous quantifiers and the Hausdorff upper bound for individual fibres.

## Inputs

Use the graph metric for X. All exponents in [UniformInverseImages.lean](../../formal/UniformInverseImages.lean) use the natural exponential. Write s₀ for the exponent called s in the paper. The formal parameters are h = H log 2, s = s₀ log 2 and a = (s₀ − Hq) log 2. The scale is r = exp(−hn). The function pⱼ(y,w) is the conditional tail density of level j−1 evaluated at y − Fⱼ₋₁(w). The nonnegative test φ is uniformly continuous and g denotes its nonnegative limiting occupation density.

A `Window` gives the numerical hypotheses at scale n with logarithmic allowance b.

* The source balls of radius r have μ-mass at least exp(−sn−b), and at most exp(b) centres of the given net lie within distance 3r of any point.
* There are at most exp(b) earlier levels j, each satisfying j ≤ n and s(n−j) ≤ b.
* For y within distance r of the image, the integrals of φ pⱼ are bounded by 2g(y) + exp(−aj+b). The kernels are nonnegative and the weighted kernels are integrable.
* Each x with φ(x) ≥ 1/2 and dist(F(x),y) ≤ r has some eligible j for which pⱼ(y,w) ≥ exp((s−a)j−b) throughout the radius-r ball around x. The index may depend on x and y.

For each accuracy e = 1/(k+1), take b = en. The earlier-level estimates in Section 4 use a fixed small τ, followed by large n. Choosing sτ and τ log 2 strictly below e leaves room for the constants and sublinear errors in the window width and kernel lower bound. The test index and accuracy can affect the starting scale.

## What Lean proves

`hits` filters the actual source net by the existence condition in Proposition 4.1. `hits_cover` shows that the resulting closed balls of radius 2r cover the tested tube. To avoid any measurable choice of centres' witnesses, `Window.charge` sums φ pⱼ over every eligible level, dividing each term by its own kernel lower bound. A witness gives charge at least 1/4 on its whole radius-r ball, contained in the radius-3r ball about its counted centre. Summing integrals and using the overlap bound proves `Window.tube_count` with the explicit estimate

```text
Qₙ(y) ≤ 8 exp(6b) (1 + exp(an) g(y)).
```

`common_event` takes only countable intersections over the weights and accuracies. `uniform_tube_bound` gives the bound with 6b replaced by εn for every ε > 0, eventually in n, simultaneously for every y. No exceptional set of targets is introduced. `zero_cost_of_covers` proves vanishing Hausdorff measure at every exponent above the covering rate divided by h, using the varying finite covers. Consequently `fibre_dimension_bound` gives graph-metric Hausdorff dimension at most a/h on the tested part of each fibre and `zero_fibre` gives dimension zero wherever the weighted density vanishes. The constant test one covers the entire fibre.

The probabilistic construction of the windows is an input. The coefficient selection and kernel lower bounds for the compact and Gaussian models, concentration and identification of the densities, the dimension lower bounds, the packing and box dimension statements, and the general inverse-image formula for arbitrary target subsets remain in the manuscript.

[Statement.lean](Statement.lean) joins the probabilistic and geometric conclusions and gives the constant-test specialisation. [Audit.lean](Audit.lean) checks all declarations in this project module and their transitive axiom dependencies.

## Verification

From the repository root with the pinned toolchain, run

```sh
lake build UniformInverseImages
lake env lean -j1 -DwarningAsError=true papers/uniform-inverse-images/Statement.lean
lake env lean -j1 -DwarningAsError=true papers/uniform-inverse-images/Audit.lean
lake env leanchecker -v UniformInverseImages
```

Build the article with three passes of pdfLaTeX.
