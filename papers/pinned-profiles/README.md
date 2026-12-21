<!-- 269 geometry -->
# Pinned distances from the ranks of local covariance matrices

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/PinnedProfiles.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Consider the distributions of distances to a pin drawn independently from a prescribed law. In odd dimension 2k + 1 the full distance distribution is absolutely continuous for almost every pin if the source has lower local dimension greater than k almost everywhere and the pin law is Ahlfors regular of dimension greater than k. In even dimension 2k the source threshold is k and the regular pin threshold is k − 1. Theorem 1.1 allows a one-sided relative mass condition on the pins.

The more general criterion counts the independent directions in the local covariance matrices of the pin law at successive scales. The distance sphere gives one additional constraint on the spatial choices. A two-point estimate for thin neighbourhoods of planes and a separate argument on common charged planes address possible dependence of these constraints. The proof also gives the lower local dimension on typical fibres and exact dimensionality for exact-dimensional sources.

The last two sections give endpoint examples. In particular an exact-dimensional pin law in odd dimension need not give the same conclusion as an Ahlfors regular one.

## Verification

The [Lean sources](../../formal/PinnedProfiles/) depend on [SpreadProjections](../spread-projections/). The main entry `PinnedProfiles.eventual_energy` gives the finite probability and covering argument in Sections 5 and 6. From a finite observation model it proves the strict stretched exponential estimate on the initial energy and the estimate for a scalar evaluation. The bound is uniform for all sufficiently late blocks. `sum_roots` handles a finite family of roots with their original masses.

The formalization includes the choice of parameters, the pairing of angular depths with spatial steps, the choice of residue class, the deduction of the full covering count from local bounds and the costs of all reverse tests. The observation model supplies the energy recursion, the terminal energy, noise tail and conditional leaf bounds, and the small-scale covering hypotheses on a stable and accurate path. An auxiliary covariance estimate transfers a bound on scalar displacements through the conditional probability test. The [reader](Statement.lean) lists the signatures. The audit checks every local declaration with its dependencies.

The continuous Fourier analysis, the two-point plane lemma, the derivation of the local covers from Euclidean geometry, the almost sure rank and radial estimates, the passage to densities and the examples remain paper proofs.

From the repository root, run

```sh
lake build PinnedProfiles
lake env lean -t0 -DwarningAsError=true papers/pinned-profiles/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/pinned-profiles/Audit.lean
lake env leanchecker -v PinnedProfiles
lake env leanchecker -v --fresh PinnedProfiles
```

Run pdfLaTeX three times in the paper directory to resolve cross-references.
