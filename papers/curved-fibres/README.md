<!-- 261 geometry -->
# Nonlinear projections and the two dimensions of self-similar fibres

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/CurvedFibres.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

AxelHu, with Codex · Preprint 261 · December 2026

Let a self-similar probability measure with positive weights have dimension $S>1$ on an attractor of Hausdorff dimension $D$. For each fixed pin the distance law is absolutely continuous. For almost every radius with respect to that law the conditional measure has exact dimension $S-1$. Its support and the entire geometric section have Hausdorff, packing, lower box and upper box dimensions $D-1$. The exceptional radii may depend on the pin.

## Planar supplement

[A common exceptional set for linear and smooth images](angles.pdf) · [Source](angles.tex)

For positive Bernoulli weights with $S>1$, one Borel set of directions of Hausdorff dimension zero works for every scalar $C^{1,\alpha}$ map whose gradient is nonzero and points outside that set almost surely. Its image law is absolutely continuous and the conditional law has exact dimension $S-1$. For linear projections outside the exceptional set, the conditional support and the full fibre have dimension $D-1$ almost surely. The projected laws and conditional supports can be compared across any given countable family of such weights.

The proof allows overlaps and reflections. It uses Hochman's structural inverse theorem with separate tolerances. Remark 1.5 explains the distinction using a fixed binary measure. The supplement is a paper proof. Its nonnegative smoothing kernel is chosen independently of the Fourier cutoff in the main paper.

## Supplement on fixed rows

[Fixed rows and nonlinear fibres for self-similar measures](pure-rows.pdf) · [Single-file source](pure-rows.tex)

Write $H$ for the derived subgroup of the identity component of the closed rotation group. Suppose its orthogonal action off the fixed space is a sum of pairwise inequivalent irreducible real representations. Theorem 1.1 of the supplement gives the curved submersion result for every $1\le q<S$, with absolute continuity, conditional dimension $S-q$ and all four dimensions $D-q$ for the conditional support and geometric fibre. In particular, the number of fixed axes is arbitrary when the moving part is the standard action of $\mathrm{SO}(m)$, $m\ge3$.

Theorem 1.2 treats spread-out row spaces whose largest $H$-invariant subspace is fixed pointwise almost surely. It gives absolute continuity, exact conditional dimension and comparison of positive weight systems. The support dimension conclusion there applies to linear families. Proposition 3.1 uses the [countable quotient formula](../compact-orbit/paper.pdf) and an average over row spaces. Example 2.1 shows why this average matters. The density tail estimates are local. Theorem 1.3 gives uniform estimates on larger compact rank families under the additional conditions stated there.

This supplement is a paper proof. It uses the main paper and Preprint 265 and can be read independently of the planar supplement. The existing Lean library covers only the results described below.

## Reading guide

- Theorem 1.3 gives the distinction between $S-q$ and $D-q$ for curved submersions of rank $q<S$. It assumes subexponential growth of the number of rotations and gives densities in $L^p$ on pieces. Sections 2–6 develop a criterion on the distribution of row spaces, a conditional convolution and a comparison after a change of weights at a symbolic cut.
- Sections 7 and 8 allow arbitrary rotations in the two cases $q=1$ and $q=d-1$. They give absolute continuity. The density estimates here are stated as integrated tail bounds on the relevant pieces. Theorem 8.1 uses a second tangent direction along a group orbit. An estimate in the fixed space handles the low active frequencies, even when the two source projections are dependent.
- In the codimension-one projection criterion the usual trimmed exponent is $t>d-2$. If the derived group has a one-dimensional fixed space, this strict inequality permits omission of the spread hypothesis. Example 8.3 shows how all projections can be singular at $t=d-2$ without that hypothesis.

## Formal results

The [reader](Statement.lean) groups the following results in the namespace `CurvedFibres`.

- In Section 3, `Split.convolution` identifies the integral of every nonnegative measurable test against a sum of two series with independent inputs after fixing the labels. `Split.conditional_main` constructs measurable restrictions with simultaneous ball bounds and exponentially small mean discarded mass. The inputs include geometric bounds on the summands, agreement on shared label histories and `Spatial`, a single-scale mass estimate for the original source.
- In Section 5, `grouped_suffix`, `high_switch`, `paired_cut` and `angleLaw_eq` handle the prefix count, switching between products of weights and identifying the sampled direction law. The pointwise Taylor bound and the projected band estimate are inputs.
- In Sections 5–6, `Cuts.compare_normalized_ae` starts from moment bounds for normalized densities integrated over the parameters. It proves equivalence of the observed measures and almost sure equality of the topological supports of their conditional kernels. It includes the normalization, transfer to open source windows and passage to a countable base.

The construction of the symbolic decomposition from a given system, the Fourier and mixing estimates, the derivation of the input moment bounds, the exact conditional dimensions and the dimensions of the sections remain manuscript arguments. Sections 7–8 use tail estimates beyond the scope of the moment comparison in Lean.

## Verification

From the repository root, using its pinned Lean toolchain, run

~~~sh
lake build CurvedFibres
lake env lean -t0 -DwarningAsError=true papers/curved-fibres/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/curved-fibres/Audit.lean
lake env leanchecker -v CurvedFibres
lake env leanchecker -v --fresh CurvedFibres
~~~

The statement file prints the main signatures. The audit walks the declarations in the library and checks their axiom dependencies. Kernel replay covers the Lean files only.
