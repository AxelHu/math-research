# Critical measure of four-corner projections

This is the Lean supplement to *Arithmetic products and the critical measure of planar projections*. Use [math-research at 00f485bc6e](https://github.com/AxelHu/math-research/tree/00f485bc6e1b5adb3c359e3415c59ddf3c77cc83) with Lean 4.29.0 and the dependencies in its manifest. From this extracted directory run

```bash
bash verify.sh /absolute/path/to/math-research
```

This builds the original library, runs its paper checks, builds the supplement in an empty directory, audits the declarations and replays the imports and the core results with `leanchecker --fresh`, then checks the angle changes in `Arc.lean` with `leanchecker` against this base. A network connection may be needed to install the original dependencies. With a previously verified absolute `LEAN_PATH` containing the pinned library and its dependencies, and the same Lean on `PATH`, run `bash verify.sh --overlay` to check just the supplement. The overlay option skips the separate base-project build and audit. The script does not install the new proofs in the library.

## What is proved

All names below are in `CornerProjection.Ratio`. A `Ratio` consists of a real number d and proofs of 0 < d ≤ 1/4. The quantifier over d is outside the almost-everywhere assertion.

- `CornerTheorem.lean` gives `sharp_angles` for genuine scalar orthogonal projections. Angles are real, with length measure restricted to (−π/2, π/2). The omitted vertical direction is one point of the space of unoriented directions. `sharp_slopes` uses x + ty. `mixed_angles` and `last_angle` cover the two regimes above 1/9. `exceptional` identifies the null-measure projections up to a null set of slopes.
- `CornerSource.lean` identifies the critical exponent with the dimension of the coded product set in the product metric. `CornerAngles.lean` treats normalization, null images in both charts and the trigonometric coordinate change.
- `Arc.lean` gives `sharp_pi` on Mattila's half-open interval [0,π) and `local_angles` on every open set of real angles containing a collision. For the latter the derivative of the tangent gives a local open map, and swapping the coordinates covers the vertical. The six final chart lemmas receive separate axiom checks and an incremental kernel replay.
- `CornerCriterion.lean` separates two intermediate propositions. `intersections` in `CornerDensity.lean` and `ninth` in `CornerNinth.lean` discharge both. No projection theorem is postulated. In `CornerPrice`, `CornerCosts` and `CornerSeparation`, a finite open-ball covering price gives a uniform lower bound for distances between level translations. `CornerHoles` and `CornerDensity` use finite roots and the density theorem.
- `CornerTangent` embeds the four addresses into the nine-address system and applies the very same gaps to the tangent images. `CornerChart` and `CornerNinth` freeze a slope on each pair of prefixes and sum the costs. `CornerSmall` handles the subcritical direction set.
- `CornerLaw`, `CornerDifference` and `CornerRadial` use the *uniform ternary law*. The spherical theorem `radial` instantiates `OriginalRadialDirection.every_center_surface`. The scalar proof uses its chart lemma `OriginalRadialDirection.slope_all` directly. `local_zero` in `CornerSupport.lean` strengthens the positive-length conclusion to every open set meeting the collision directions. There is no interior assertion.
- `CornerPositive`, `CornerGap` and `CornerQuarter` handle injective projections, a separated interval, and the impossibility of injectivity at 1/4. `CornerLevels`, `CornerExact`, `CornerHull`, `CornerMass` and `CornerUniform` give `touching`, `uniform_slopes` and `uniform_ninth`. In these last two the slope is fixed before the ratio varies. Neither argument uses the radial theorem.
- `Routes.lean` is outside the proof imports. It checks which declarations are actually used and tests the transitive axioms of all constants in the 25 core modules, including dependencies. A fresh replay is a separate check in the same Lean kernel.

The general planar difference-set criterion, its separate homogeneous radial proof and statements about the literature are outside this supplement. For the analytic product theorem see the [original coverage table](https://github.com/AxelHu/math-research/blob/00f485bc6e1b5adb3c359e3415c59ddf3c77cc83/papers/multiplicative-convolutions/COVERAGE.md).
