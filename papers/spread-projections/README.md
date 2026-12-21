<!-- 267 geometry -->
# Absolute continuity and slicing for spread-out families of projections

[Paper](paper.pdf) · [Source](paper.tex) · [Lean library](../../formal/SpreadProjections.lean) · [Statements](Statement.lean) · [Audit](Audit.lean)

For a probability measure whose lower local dimension exceeds the target dimension q almost everywhere, the typical projected measure is absolutely continuous under a spread-out parameter law. For matrices only rank-one normals need to be tested. Theorem 1.2 includes nonlinear maps with transversality on short chords whose images nearly coincide.

* Section 2 estimates a single Fourier band. Its bound on the source is only at the terminal scale. The parameter test uses the full interval of scales.
* Section 3 deduces averaged density and translation estimates and a finite-resolution projection inequality. The bound for the integral of the p-th power is linear in the source mass with the Frostman constant fixed.
* Sections 4 and 5 compute conditional information at finite and infinite observation depths. For a source of exact dimension S greater than q, the fibre measures have exact dimension S − q. The paper also gives sharp bounds for irregular sources.
* Section 6 constructs a family of singular projections of the critical exceptional dimension. Each projected law has full dimension, and the union of the projected supports in the given chart has zero volume.

## Verification

The [Lean files](../../formal/SpreadProjections/) prove the finite probability argument in Section 2. The main entry is `SpreadProjections.Tilt.local_integral`. It bounds a scalar evaluation on the initial event of a finite observation tree. In particular the proof constructs the changed probability law, including the zero-denominator case, and obtains the joint relative entropy and instability budget. It accounts for every intermediate depth of the reverse tree before selecting a witness. The original law at the reverse observation comes from the product of the source and noise variable with the independent parameter.

The finite estimate assumes the conditional energy recursion, terminal energy and scalar evaluation bounds, a geometric obstruction stated using the original laws and bounds on the probabilities of the two exceptional events. The exponential bound on the initial energy and the scalar power saving are conclusions. See [the reader](Statement.lean) for the complete hypotheses. The audit traverses every local declaration and its dependencies.

The continuous conditional laws, construction of the energies in a Hilbert space, translation estimates, geometric verification of the obstruction, exceptional event estimates and subsequent projection and slicing theorems are proved in the paper. They are outside the Lean verification.

From the repository root, run

```sh
lake build SpreadProjections
lake env lean -t0 -DwarningAsError=true papers/spread-projections/Statement.lean
lake env lean -t0 -DwarningAsError=true papers/spread-projections/Audit.lean
lake env leanchecker -v SpreadProjections
lake env leanchecker -v --fresh SpreadProjections
```

Run pdfLaTeX three times in the paper directory to resolve cross-references.
