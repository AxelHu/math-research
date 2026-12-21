<!-- 170 geometry -->
# Exceptional pins and polynomial observations

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/MovingExceptions.lean) · [Statement checks](Statement.lean) · [Audit](Audit.lean)

Let $Y$ be a real analytic image of a finite product of self-similar sets or laws, of dimension $t>k$. Put $s=\lceil t\rceil$ and let $r$ be the maximum rank of the analytic parametrization. We bound exceptional parameters for positive volume, absolute continuity, and conditional dimensions.

* For $k$ external pins and analytic strictly convex norms, the sharp exceptional codimension is $s-k+1$. Linear rows may replace any proper subset.
* For degree at most $D$ or homogeneous degree $D$ the sharp bound is $H(r)-H(r-s+1)-k+1$, with $H(j)=\binom{j+D}{D}$ or $\binom{j-1+D}{D}$ respectively.
* Products of univariate analytic spaces obey the same formula with $H(j)$ the product of the largest $j$ dimensions among the smallest $r$.
* For systems closed under fixing coordinates, write $D_r(i)$ for the least loss of dimension on discarding $i$ variables from any retained $r$-set. The sharp two-row answer is $\min(2D_r(s-2),D_r(s-1)-1)$. For three or more outputs, a common null direction can move with the coefficients.

In the four-variable example of §8.2, a 147-dimensional parameter space contains a 136-dimensional family factoring through three variables. The family gives null images whenever the first input has null projection. The general lower estimate gives codimension 11. The best of the output quotient constructions has codimension 12.

For a fixed product of strongly separated line sets in distinct clock classes, let $j_c$ be the maximum number of coordinates of total dimension at most $c$. The sharp exceptional codimension for linear maps is $\min_{1\le c\le k} c(r-j_c-k+c)$. For Euclidean distances with at least two outputs, including mixtures with linear rows and at least one distance, the sharp answer is $\min_{1\le c<k} c(r-j_c-k+c+1)$. For one or two observations from the spaces in §10 the answer uses the actual dimension losses of the coordinate restrictions. A pair of quadratics on four line sets of dimension $5/8$ each gives codimension ten, compared with the uniform bound of eight.

For three polynomials or homogeneous forms we find four competing exceptional families on the same fixed product. The fourth is obtained by allowing a linear combination of the inputs to vary. In ten variables the resulting codimension for triples of quadratics can be 32, below the three output-quotient values of 49, 40 and 33. The image is null for the entire 166-dimensional family in the 198-dimensional coefficient space.

## Verification

The Lean library certifies the following parts of the argument. No statement here claims an end-to-end Lean proof of the projection or absolute continuity theorems.

| Paper | Lean entry points | Scope |
| --- | --- | --- |
| §2 | [cover](../../formal/MovingExceptions/TubeCover.lean), [incidence](../../formal/MovingExceptions/TubeIncidence.lean), [dyadic](../../formal/MovingExceptions/DyadicIncidence.lean) | Sequential rounding in a normed space, the uniform-threshold bound, and the full integral and exceptional weight in Lemma 2.2, with an adaptive first passing scale. |
| §2 | [minor_witness](../../formal/MovingExceptions/MinorWitness.lean), [pullback_ball](../../formal/MovingExceptions/KernelChart.lean), [ball_weight](../../formal/MovingExceptions/TransverseWeight.lean) | The closed-ball obstruction for an actual perturbation of a stopped frame gives the power bound on bad cylinder mass. The hypotheses include a parameter cell with the tube bound, Taylor and continuation estimates, and power sublevels for the sum of squared minors on addresses. The bin and separation constants precede all cells and scales. |
| §2 | [score_test](Statement.lean), [analytic_score](../../formal/MovingExceptions/MotionDet.lean), [rectangle](../../formal/MovingExceptions/RegularMotion.lean) | Surjectivity at a reference point gives full rank on a rectangle. A kernel projection and the sum of squared minors vary analytically there. The tests use a compact set of orthonormal frames. Each subspace may use its own nonzero witness inside each small ball. |
| §2 | [prepare](../../formal/MovingExceptions/MotionPatch.lean), [common_radius](../../formal/MovingExceptions/CompactMotion.lean), [with_tubes](../../formal/MovingExceptions/AverageTubes.lean) | Given uniform source sublevels, the local Taylor and continuation bounds and a radius for a compact family of normalizations can be fixed in advance. The estimate for disjoint cylinders passes from a separate tube test for each cylinder to the averaged bound, with a power saving on the bad mass. |
| §3 | [dimH_anchors](../../formal/MovingExceptions/PinAnchors.lean), [individual_pins](../../formal/MovingExceptions/IndividualPins.lean) | From smooth anchors on a patch, equality near each point of the locus and affine span of the vertical derivatives to the simultaneous Hausdorff dimension bound. Includes anchor selection, differentiation, block surjectivity, the local inverse and the countable cover. |
| §4 | [analytic_constants](../../formal/MovingExceptions/Analytic.lean), [pairing_bound](../../formal/MovingExceptions/Pairing.lean), [moving_row_estimate](../../formal/MovingExceptions/MovingCount.lean) | The actual ring on a connected open domain, the field inequality, and differentiation of moving spans. Tangent velocities are given by differentiable curves admitting lifts of the scalar members. |
| §5 | [jet_loss](../../formal/MovingExceptions/Jet.lean), [polynomial_price](../../formal/MovingExceptions/PolynomialPrice.lean) | Initial exponents and logarithmic Jacobian minors for polynomials and forms. Inputs include a regular polynomial slice, injective evaluation, its chain rule, and a rank or motion obstruction. |
| §6 | [faithful_plane](../../formal/MovingExceptions/Planes.lean), [tensor_price](../../formal/MovingExceptions/TensorPrice.lean) | Inverse function theorem, analytic continuation, specialization of minors, tensor independence, and the loss estimate for a selected regular coordinate system. |
| §7 | [coordinate_price](../../formal/MovingExceptions/CoordinatePrice.lean), [intrinsic_price](../../formal/MovingExceptions/Intrinsic.lean), [two_profile](../../formal/MovingExceptions/Profile.lean) | From the coordinate dimensions to every tangent estimate in the minimum. In the full-coordinate case the restricted derivative is constructed directly from analytic partial derivatives. |
| §8.2 | [eleven](../../formal/MovingExceptions/Eleven.lean), [null_exception_dimension](../../formal/MovingExceptions/NullDirection.lean) | The 49-term system and all its coordinate counts, the tangent upper bound 136, an actual smooth chart of dimension 136, and the zero-volume image for every parameter in that chart given a null first projection. |
| §9 | [threshold_loss](../../formal/MovingExceptions/Threshold.lean), [rank_budget_codimension](../../formal/MovingExceptions/RankBudget.lean), [budget_endpoint](../../formal/MovingExceptions/RankBudget.lean) | The price cutoff, the restriction on the field rank, and the individual codimension estimates from the tangent hypotheses. See [strict_tests](../../formal/ResonantClocks/StrictTests.lean) in #164 for the strictness criterion. |
| §10 | [one_combination](../../formal/MovingExceptions/FixedFamilies.lean), [vector_factor](../../formal/MovingExceptions/SmallFactors.lean), [all_rank_costs](../../formal/MovingExceptions/FourCosts.lean), [quadratic_ten](../../formal/MovingExceptions/Ten.lean) | Null-image families from small projections and the numerical rank estimates for the four-factor example. For quadratics the full monomial basis, the self-similar covers and a 20-dimensional exceptional family in 30 dimensions are verified directly. |
| §11 | [generator_ends](../../formal/MovingExceptions/GeneratorEnds.lean), [codimension](../../formal/MovingExceptions/GeneratorCodimension.lean), [thirty_two](../../formal/MovingExceptions/ThirtyTwo.lean) | The extremal degree calculation for all numbers of variables, including zero or one base variable, and both codimension expressions from the normalized generator count. For triples of ordinary quadratics the whole 166-dimensional family is verified in the full basis, with an unrestricted last pair of coordinates and direct affine covering hypotheses on the first eight sets. |

For the standalone library, the paper supplies the source sublevel estimates and transverse Fourier inputs, the selection of parameter charts and their rank conditions, the geometric arguments for norm spheres, passage to conditional measures and sets, and the general sharpness examples. In §10 the clock-class dimension formula, the geometric source of the rank hypotheses, the matching upper bound on exceptional dimension and equality cases using Besicovitch–Federer remain in the paper. The common generator argument of §11, the sharp dimension upper bound for exceptional triples and the equality case of the projection theorem are also on paper. The §8.2 formal example starts with a set whose first coordinate has measure zero. Its dimension and construction from self-similar systems are justified in the paper.

### Cross-paper supplement for §2

[MovingLinks](MovingLinks.lean) connects the local estimates above to [#164](../resonant-clocks/) and [#168](../conditional-powers/). The following statements are checked separately from the standalone library.

* [ParameterWindows.from_frostman](MovingLinks/ParameterWindows.lean) starts with a bounded probability in dimension $b$ satisfying an open-ball bound of exponent $b-d+\gamma$, where $1\le d\le b$ and $0<\eta<\gamma/2$. It fixes the number of layers and a power bound on the discarded mass before the scale $M\ge2$ is chosen. Each cell admits the incidence estimate for every finite weighted test satisfying the separation and pivot-error hypotheses in `CellIncidence`.
* [Similarities.law_eq](MovingLinks/SimilarityData.lean) identifies the coded address law with the product of the self-similar laws. [Similarities.strict_family](MovingLinks/StoppedStrict.lean) transfers strictness at one matrix to the compact family of normalized stopped frames, including its limit points. It assumes lower semicontinuity and exact local dimensions for all linear observations with $k$ and $k+1$ outputs.
* [local_motion](MovingLinks/LocalMotion.lean) constructs a patch with uniform sublevel, Taylor and continuation estimates. It uses full self-similar factors, analyticity and surjectivity at the reference pair, and a spanning witness for each required subspace in every sufficiently small source ball.
* [original_cell](MovingLinks/FullCell.lean) starts from bounded measurable similarity coding with positive digit probabilities and bounded positive log steps, an annular Schwartz cutoff, and a compact family of surjections. In addition to the dimension assumptions above, it requires full projection dimension and a strict gain for every unit kernel direction on that family. It gives an open neighborhood, a positive power and a finite constant in [CellEstimate](MovingLinks/AveragedPower.lean), uniformly over admissible cells, scales and finite disjoint cylinder families.
* [patch_cell](MovingLinks/PatchCell.lean) applies that estimate on a patch. It retains the source pushforward identity, cell flatness and size, cylinder diameter, frame bounds and membership of the reference matrices in the chosen neighborhood. The result bounds the weighted sum of band integrals on one cell.

Applications still have to supply the required charts, spanning and dimension hypotheses and compatible local data. The supplement stops before the global passage to absolute continuity, conditional measures and sets.

## Reproduction

From the repository root, after building the pinned mathlib v4.29.0 dependency, run

    python3 papers/moving-exceptions/verify.py --out /path/to/new-build

Use a new output directory. The checker uses the nine locked package checkouts and their existing dependency objects, excludes project build directories, builds every reachable local module with all warnings as errors, checks the independent statements, audits every declaration and replays the kernel twice, including a fresh environment. It records versions, source hashes and logs. Only propositional extensionality, classical choice and quotient soundness are permitted.

For the separate [supplement checker](verify-links.sh), run from the repository root with another new output directory.

    lake build MovingExceptions ResonantClocks ConditionalPowers
    lake env bash papers/moving-exceptions/verify-links.sh /path/to/new-links-build

This compiles the fourteen proof modules and their root with warnings as errors, runs [LinksAudit](LinksAudit.lean) over every declaration in those fifteen modules and performs one ordinary kernel replay. It uses the pinned upstream libraries, including ExactOverlaps. The two replays in the standalone checker cover MovingExceptions alone.

Run pdflatex three times in this directory to typeset the modular TeX source.
