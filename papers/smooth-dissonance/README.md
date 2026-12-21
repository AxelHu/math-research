<!-- 294 geometry -->
# Smooth images and dissonance for nonlinear conformal measures

AxelHu, with Codex · Preprint 294 · [PDF](paper.pdf) · [TeX](paper.tex)

Consider a finite analytic conformal system with no simultaneous conformal change to similarities, in the setting of Section 1. The source is a positive Hölder law of dimension $s$. The branches may overlap.

* Theorem 1.1 characterizes dissonance with **every** independent exact-dimensional partner of dimension $t$. The convolution has exact dimension $\min(d,s+t)$ for all such partners if and only if every affine hyperplane has source mass zero. The same criterion characterizes absolute continuity for all partners with $s+t>d$.
* Theorems 1.2 and 1.3 give pointwise bounds for smooth observations. The tangent test uses $(D_yP)^{-1}D_zP$ in the intrinsic source coordinates. It covers submersions in the first variable and some curved immersions, including $(z,z^2)+y$. Above the threshold the law is a countable sum of positive pieces with densities of positive Besov order.
* Proposition 1.4 allows short intervals of good information growth on a set of levels of density one. The test agrees almost surely with the long-window criterion at every window proportion, simultaneously. Section 1 gives an exceptional support point where they differ.
* Theorem 7.1 allows an arbitrary joint second input $(y,v)$ independent of the source. For the observations $P(z,y,v)+Sv$ and a joint law of exact dimension $t$, put $\gamma=s+t-D$. For $v\in\mathbb R^b$ and $0<\gamma\le b$, the matrices with output failing absolute continuity have Hausdorff dimension at most $Db-\gamma$. For $\gamma>b$ there are no exceptions. Section 7 attains the bound for all integer losses $1,\ldots,b$.

The analytic input is the [joint local limit theorem of Preprint 292](../derivative-decay/paper.pdf). Summing its Gaussian profile over possible stopping lengths removes a scale factor from the finite-window estimate in Proposition 5.1. [Preprint 290](../two-lines/paper.pdf) supplies the planar context for the hyperplane condition.

## Lean scope

The [library](../../formal/SmoothDissonance.lean) and [statements](Statement.lean) are independent of the Lean files of the cited papers.

* `Mixture.submultiplicative` and the initial block lemmas bound power sums for conditional mixtures. The first block can absorb a fixed multiplicative loss using only a vanishing bad mass. The removal lemmas sum the resulting tail estimates across scales.
* `Windows.sparse` concatenates arbitrary backward steps with an explicit charge for missed levels. The renewal and frequency modules sum over lengths and cells under the stated local estimates. The band estimates combine energy inputs and masses.
* The joint estimates treat the quadratic sum over fine cells, its parameter average, product inputs and scale witnesses. `Parameters.dimension` computes the codimension of the matrix subspace used in the example. The normal rank bounds use the indicated linear algebra hypotheses.
* `Reconstruction.variable_windows` gives actual absolute continuity of a finite weakly regular measure under weak reconstruction by integrable bands, quantitative band bounds and the window growth hypothesis.

The geometric tests, local limit theorem, Fourier identities and estimates that supply the analytic hypotheses, pointwise dimension arguments, exceptional-set and sharpness proofs are on paper. The library does not formalize the full projection or convolution theorems.

## Verification

From the repository root with the pinned toolchain, run

```sh
lake build SmoothDissonance
lake env lean -j1 -t0 -DwarningAsError=true papers/smooth-dissonance/Statement.lean
lake env lean -j1 -t0 -DwarningAsError=true papers/smooth-dissonance/Audit.lean
lake env leanchecker -v SmoothDissonance
lake env leanchecker -v --fresh SmoothDissonance
```

[Audit.lean](Audit.lean) inspects all 19 modules and permits only the three standard Lean axioms. Run pdfLaTeX three times in the paper directory to resolve cross-references.
