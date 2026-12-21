<!-- 271 geometry -->
# Pinned distances with one regular marginal

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/PairedEntropy.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

Let the source and the pin be independent probabilities in dimension d ≥ 2. Suppose their lower local dimensions are at least s and t almost surely, where s > d/2 and s + t > d. If either local dimension exists almost everywhere, the full distance law is absolutely continuous at almost every sampled pin. The dimensions may vary from point to point. For absolute continuity alone, the end of Section 5 also gives an explicit positive tolerance for oscillation of the pin dimension.

For an exact-dimensional source, the Hausdorff dimension bound d − s on exceptional pins is attained. Theorem 6.1 controls the conditional information uniformly from a finite observation of the distance to an exact observation. In particular the lower local dimension of the conditional measure on a typical distance sphere is the lower local dimension of the source minus one.

The two proofs use different orientations of the directions between the points. Section 2 tests a terminal interval of scales in the source. Section 4 compares spatial descendants of a noisy distance fibre with angular descendants seen from that source point. In a tangent space their covering numbers satisfy a reciprocal bound.

## Verification

The [Lean sources](../../formal/PairedEntropy/) depend on [SpreadProjections](../spread-projections/) through [PinnedProfiles](../pinned-profiles/). The main entry `PairedEntropy.eventual_euclidean` proves the exponential bound in the finite probability model of Section 4. It includes the two conditional entropy sums with different conditioning variables, the entropy cost of light children, the reverse cap summation, the observation tail comparison, the choice of parameters and the reverse pairing of depths.

The geometric argument uses actual Euclidean representatives satisfying norm, normal component and mixed scalar product bounds. It proves the Gram–Schmidt recursion, the count for the two grids and the product estimate for the selected children. The [reader](Statement.lean) also lists the version with an abstract product bound, and finite estimates for other schedules. The audit checks all local declarations and their dependencies.

The observation model supplies the profile and noise estimates, cap and ball inputs, and the hypotheses on the Euclidean representatives. Continuous Fourier analysis and comparison of translated profiles, radial projection results, the passage to conditional measures on spheres, and the examples remain paper proofs.

From the repository root, run

```sh
lake build PairedEntropy
lake env lean -t0 -DwarningAsError=true papers/pinned-marginals/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/pinned-marginals/Audit.lean
lake env leanchecker -v PairedEntropy
lake env leanchecker -v --fresh PairedEntropy
```

Run pdfLaTeX three times in the paper directory to resolve cross-references.
