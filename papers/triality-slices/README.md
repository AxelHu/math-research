<!-- 327 geometry -->
# Hölder densities and slices from hyperbolic triality

AxelHu, with Codex · Preprint 327 · [PDF](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/TrialitySlices.lean) · [Statements](Statement.lean) · [Audit](Audit.lean) · [Exact checks](checks/verify.py)

## Results

The paper constructs strongly separated Möbius systems in six dimensions, of dimension below and arbitrarily close to six, admitting no simultaneous reduction to similarities. The group is an arithmetic lattice in the isometry group of hyperbolic seven-space. The analysis applies both to these attractors and to limit sets of convex cocompact subgroups of the chosen lattice when their dimension satisfies $D>11/2$.

For real-valued $C^{1,\gamma}$ submersions with $0<\gamma\le 1$, the image of Hausdorff measure has a Hölder density $g$. At every level the unnormalized conditional measure is comparable to the geometric Hausdorff measure of dimension $D-1$ on the fibre. A zero of the density on the image forces a strict drop in the upper box dimension of that fibre. In a finite chart these conclusions apply also to distances from every centre. Section 7.4 gives a positive reciprocal coarea constant for scalar observations.

The argument combines three conjugate characters of a trialitarian group, a mixed Clifford supertrace identity, a count for inverse hyperspheres, and an estimate for two nearly tangent spherical layers. The paper uses no earlier papers in this series as proof dependencies.

## Lean scope

The library uses Mathlib and no other local paper library. Its root is `TrialitySlices`. The statement file gives both the real-pair separation inequality and the density criterion with the raw Lipschitz cost of scalar kernel smoothing.

| Modules | Verified step |
| --- | --- |
| `Clifford` | Ordinary trace cyclicity and the anticommutation of the grading element give the mixed supertrace identity and its dual norm bound. |
| `RationalGap`, `CubicGap` | For the rational ground field, pass from Roth's finite exceptional set of rational values to a uniform bound, factor the half-spin difference, and control the last integral coefficient by the three conjugate values. |
| `Weights`, `Heights`, `Separation` | The half-spin weight product, determinant square, expansion and conjugacy exclude a zero difference. From height, cubic and lift data obtain the least singular value bound with any exponent above three. |
| `LayerEnergy`, `SpatialCover` | At most two hits per coarse spatial cell, one per sign. Sum the dyadic bands in a real Hilbert space to bound the squared norm from the two-layer integral estimate. |
| `Scales`, `Smoothing`, `UniformLimit` | Select exponents at the strict dimension threshold. Pay for smoothing by Cauchy–Schwarz. Close the recurrence with all coarser levels in its premise, obtaining uniform convergence at a geometric rate. |
| `Density`, `Holder` | A finite positive measure tested by shrinking probability kernels has the resulting continuous density. Expanded closed intervals capture both endpoints. A Lipschitz cost $2^{n\ell}$ and convergence rate $2^{-n\alpha}$ give Hölder exponent $\alpha/(\ell+\alpha)$. |

The entry point `TrialitySlices.density_of_layers` is conditional. It requires the arithmetic lift data for the rational example, Roth's finiteness theorem, and the spatial cover, pair integral, smoothing and approximation data for the increments. These are explicit hypotheses in `ArithmeticPair`, `SpatialCover`, `Increment` and `Approximation`. The theorem does not assume any prior absolute continuity.

The uniform recurrence in Section 5 is indexed by all normalized round levels. The separate scalar density criterion assumes increment data at every output of one approximating sequence. The passage from round levels to these local estimates for $C^{1,\gamma}$ observations is proved in Section 6 on paper. The arithmetic data in the formal entry point use the rational ground field.

The formalization does not construct the lattice, prove Roth's theorem, instantiate the Clifford matrices or verify the geometric and analytic data for a specific conformal system. In particular Lemma 4.1 on cancellation, the localization argument in Section 6, the statements about fibres, and the application to pinned distances are proved on paper.

## Verification

Run `lake build TrialitySlices`, then `lake env lean -j1 -DwarningAsError=true papers/triality-slices/Statement.lean` and the same check on `Audit.lean`. Replay with `lake env leanchecker -v TrialitySlices`.

Run `python3 papers/triality-slices/checks/verify.py` using only the standard library. Four pairs of exact rational Clifford products check all 64 basis entries of the mixed identity, the Lorentz matrices and the determinant factor. Two pairs are singular. These examples test signs and scaling. No membership in the arithmetic lattice is claimed. The script also checks one rational choice of frequency exponents. Three passes of pdfLaTeX build the paper.
