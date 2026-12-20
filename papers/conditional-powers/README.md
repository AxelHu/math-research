<!-- 168 geometry -->
# Conditional convolution, projection exceptions and pinned graphs

[Paper (PDF)](paper.pdf) · [TeX](paper.tex) · [Lean library](../../formal/ConditionalPowers.lean) · [Audit](Audit.lean)

Let $Y\subset\mathbb R^m$ be a real analytic image of a finite product
of self-similar sets, with Hausdorff dimension $t>k$. No arithmetic,
rotation or separation hypothesis is imposed.

* The set of $k$-planes onto which $Y$ projects to zero volume has
  Hausdorff dimension at most $k(m-k)+k-\lceil t\rceil$. This is sharp
  for every real $t\in(k,m]$. Outside countably many rank obstructions,
  the remaining exceptional set has dimension at most $k(m-k)+k-r$,
  where $r$ is the generic differential rank of the analytic map.
* Order a graph starting with independent pinned vertices, with at
  most $k$ earlier neighbors at each later vertex. For a full-dimensional
  set of choices of pins from $Y$, the list of edge lengths of points
  of $Y$ has positive volume. One may mix strictly convex norms
  analytic off zero and inner products. The threshold is optimal for
  the class of graphs, already for stars.

There are absolute continuity and exact conditional dimension results
for measures. In particular, for affine images the projection density
itself has an $L^1$ power modulus of translation and belongs to
$L^{1+\varepsilon}$ off the specified exceptional set.

The new estimate is for independent sums of a **conditional** law:
one first prescribes a small cell of a projection and then convolves
in the transverse directions. It uses the
[product dimension formulas](../resonant-clocks/),
[countable tests](../product-fibres/) and
[simultaneous caps and localization](../tangent-bands/).
For the integer sharpness examples see [null projections](../gaussian-pins/).

## Verification

See the [coverage table](COVERAGE.md) for the current statement of each result and the hypotheses retained.

### Returns in the original systems

[ReturnStatement.lean](ReturnStatement.lean) gives uniform return words
and a fixed finite family of auxiliary words for the original similarities.
For the set and box dimension formulas the external inputs include exact
projected dimensions and the formula for the restricted product laws.
Analytic observations also use a covering bound on affine slices, proved
here for affine observations. Lower semicontinuity of projected dimensions
gives attainment of the inner minimum for each restricted system.
The outer optimization is a supremum.

### From projected dimensions to a common exceptional set

[Projection inputs](ProjectionInputs.md) derives a common grid entropy
increment and invariance under normalized frames. Its hypotheses include
the affine coding data, positive letter probabilities, almost sure
log-ball limits for linear projections and lower semicontinuity. See the
[grid statement](ProjectionStatement.lean) and its
[all-past](PastProjectionStatement.lean), [few-history](FewProjectionStatement.lean)
and [tail](TailProjectionStatement.lean) consequences.

The [conditional convolution statement](ConvolutionStatement.lean) uses
the restricted conditional law. The [physical band statement](BandProjectionStatement.lean)
uses orthogonal projection in the original space. These checks cover
Propositions 3.1 and 4.2 with the projection inputs above.

[The orthogonal measure theorem](GrassmannStatement.lean) gives a Borel
cover of the exceptions, of dimension at most $k(m-k)+k-\lceil t\rceil$.
[One cover works for all positive-mass sets](PositiveProjectionStatement.lean),
including sets measured by outer mass. See the [two projection families
and rank conditions](ProjectionInputsAndExceptionalSets.md) and the
[positive-volume deduction](PositivePlaneImages.md). The proofs keep the
rank and cost tests, analytic nullity, the local dimensions of projections
and joint projections, semicontinuity, the source and image dimensions and
the chart Frostman principle as explicit inputs. The single-witness
corollary requires an appropriate measure for the chosen set.

### Exact exceptional sets for the sharp examples

For the product source with a uniform cube and an independent scalar law on a null set, a plane is exceptional precisely when the cube directions fail to span it. On that Schubert variety the image has zero intrinsic volume and the law is mutually singular with volume. On every other plane the law is absolutely continuous and the image has positive volume. See the [two alternatives](SharpExceptions.md) and their [statement](SharpExceptionStatement.lean).

For the integer examples the [endpoint argument](SharpEndpoints.md) reduces all dimensions and all mixed stars to [one direction](SharpEndpointStatement.lean). A [direct collision estimate](GaussianGridProjections.md) for the 169-map rotating grid proves exact local dimension one in every line direction. A dense Gδ of directions also has null projected sets. The [unconditional conclusions](GPAllDirectionsStatement.lean) therefore give the exact exceptional plane sets at every real parameter and a star example for every number of arms and all pins. The pointwise full-measure sets in the line dimension theorem may depend on the direction.

The general positive projection and graph theorems retain their own hypotheses. The separate argument via the attained rank formula in [OriginalSharpPaper](../../formal/ConditionalPowers/OriginalSharpPaper.lean) also remains available.

### Orthogonal projection and the fibres of the rotating grid

[Projection from full product sources](ProductProjections.md) derives the measure and single-approximant conclusions from shared data. The [set theorem](ProductProjectionStatement.lean) lets the approximating source depend on the threshold. It still assumes the stated dimension and semicontinuity inputs.

For the rotating 169-map grid the [directions with zero length or singular projection](GaussianGridSlices.md) each form a dense Gδ of Hausdorff dimension zero. The [two exceptional sets](GPExceptionalDirectionsStatement.lean) need not be identified with one another. Outside a zero-dimensional set the projected probability is absolutely continuous and almost every value sampled from it has the expected slice dimension.

For Lebesgue-almost every angle, [length on the entire projected set](GaussianGridLocalSlices.md) is equivalent to the projected probability. The [local conclusion](GPLocalSlicesStatement.lean) holds at almost every such value simultaneously on all open sets meeting the fibre. The [cylinder counts](GaussianGridMultiplicity.md) oscillate after critical normalization, even though their logarithmic growth rate exists on each of these open pieces. The [three estimates](GPBranchCountStatement.lean) distinguish Lebesgue values for a fixed direction, subsequences in an absolutely continuous direction and the almost-everywhere angular result.

### Projections and pinned configurations

**Unconditional sharpness in Theorems 1.1 and 1.2.** [OriginalDustSharp.projection and star](../../formal/ConditionalPowers/OriginalDustSharp.lean) remove the remaining input for the integer and pin-equality examples via a different finite equal-weight source, not a proof of the GP 169-map all-directions statement. For the four-corner dust, one dense family of rational directions gives finite-word overlap and a null compact projected carrier. A second dense family has prefix scores separated on an integer lattice; in open slope neighborhoods this gives arbitrarily good block estimates. The [actual Bernoulli block recursion](../../formal/ConditionalPowers/OriginalDustBlocks.lean) and all-radius estimates feed a countable Baire intersection. [Every point of the same compact null projection](../../formal/ConditionalPowers/OriginalDustDimension.lean) has local dimension one. The [actual scalar probability and attractor satisfy a four-map similarity equation](../../formal/ConditionalPowers/OriginalDustIFS.lean), with no Fourier, separation or all-directions dimension hypothesis. The [same single strongly separated Euclidean-plane source](../../formal/ConditionalPowers/OriginalDustPaper.lean) has four strongly separated pieces, its natural invariant law, and precisely these scalar pushforwards. The separate upstream construction and dimension inputs for the positive applications are still explicit.

**Common original return images for Theorems 1.1(2) and 1.2(2).** [OriginalReturnApplications.original](../../formal/ConditionalPowers/OriginalReturnApplications.lean) gives both applications from one family of actual positive self-similar product address laws, placed inside the analytic domain by invertible changes of variables. The [compact-carrier and probability identity](../../formal/ConditionalPowers/OriginalReturnCarrier.lean), [all Cartesian-power dimensions](../../formal/ConditionalPowers/OriginalReturnDimensions.lean), [generic rank invariance](../../formal/ConditionalPowers/OriginalGenericRank.lean) and [ordinary plane theorem for each heterogeneous member](../../formal/ConditionalPowers/OriginalFamilyPlanes.lean) are proved, not required. The smaller remainder has dimension at most b−r+k for the rank of the single original map; the Schubert union has the rounded bound. The other conclusion is a full-dimensional nonempty family of distinct good pins for genuine norm or mixed graphs. The unconditioned Section 2 dimension data and cited Section 7 construction of these systems and the countable box cover are still explicit inputs. The [raw finite similarities and translations](../../formal/ConditionalPowers/OriginalBareSource.lean) construct the coding series, all clock and radius bounds, product probability and compact carrier. [The defining-system endpoint](../../formal/ConditionalPowers/OriginalBareApplications.lean) handles both set theorems and the graph measure theorem without a supplied coding map. [OriginalAnalyticImages.sets](../../formal/ConditionalPowers/OriginalAnalyticImages.lean) uses exactly G(X∩Ω) and its actual return inclusions; neither the global measurability nor the behavior of G outside Ω is restricted. [Actual mixed-star pieces](../../formal/ConditionalPowers/OriginalFamilyStarPieces.lean) recover the L¹⁺ᵋ density and translation bound for each unmodified central cylinder, even with different pin systems, from the two halves of the joint rank minimum.

**Theorem 1.2 from fixed original systems.** [OriginalGeometricGraph.singleSource](../../formal/ConditionalPowers/OriginalGraphSingleSource.lean) starts from one full positive coded product and its analytic observation on a connected open domain meeting the true attractor. It proves absolute continuity of the edge law and exact dimension nt−e for its a.e. conditional configuration probability for arbitrary permitted mixed-edge order. This is for the original unnormalized restriction, not just a conveniently scaled probability: the normalizer is built from the positive true domain, finite powers and conditional probabilities are transferred back. For the set statement, [OriginalFamilyGraphSet.fromLimit](../../formal/ConditionalPowers/OriginalFamilyGraphSet.lean) starts with the countable Section 7 compact-image probabilities and upper-box cover. Each approximant may use different alphabets, products, similarities, probabilities and an invertible analytic change of variables. Independent heterogeneous earlier vertices are flattened via actual finite product marginal identities. All required mixed-star sources and coordinate transports are proved. [OriginalGraphArity.Data](../../formal/ConditionalPowers/OriginalGraphArity.lean) groups the ordinary/joint dimension labels, lower semicontinuity, invariance, attained rank-plus-cost formulas and the two unconditioned grid estimates. They depend on the arity, not the graph, chosen pins or its histories. This does not prove those cited upstream dimension or subsystem approximation results themselves.

**Scalar analytic nullity from full positive similarity systems.** [OriginalSimilarityLaw.full](../../formal/ConditionalPowers/OriginalSimilarityLaw.lean) takes finite alphabets, positive letter laws, similarity linear parts of ratios in (0,1), translations, and full affine span in each factor. It constructs the coding map by a uniformly convergent series, derives uniform clock bounds and carrier radius, then shows every nonzero real-analytic scalar on a connected open set has zero set of zero restricted product mass. The argument uses a countable cover by regular zeros of derivative tensors, quantitative two-point tangent slabs on compacta and the actual finite stopped mixtures. Uniform inverse bounds are proved only for positive-weight frames. No absolute continuity of the source is assumed. The [nonlinear Grassmann](../../formal/ConditionalPowers/OriginalGrassmannProductLaw.lean) and [set approximant](../../formal/ConditionalPowers/OriginalApproximantProductLaw.lean) sources and [actual mixed graph source](../../formal/ConditionalPowers/OriginalGraphProductSource.lean) no longer require scalar analytic nullity for the centre or pin marginals; the latter may be individually unnormalized when their product is the specified probability. Does not prove the cited dimension/entropy or compact-subsystem approximation theorems.

**Frostman tests at the critical exponent.** For an analytic subset of Euclidean space and any nonnegative exponent, [positivity of Hausdorff measure](AnalyticFrostmanStatement.lean) is equivalent to a probability with a single power bound for every center and every positive radius, carried by a compact subset of the given set. This includes positive measure at the Hausdorff dimension. To prove that an analytic exceptional set is null, it even suffices to find one point outside it on every compact carrier of every such probability.

**Borel Frostman and the actual Grassmann source.** For every Borel subset of Euclidean space of Hausdorff dimension greater than p, [OriginalBorelFrostman.probability](../../formal/ConditionalPowers/OriginalBorelFrostman.lean) constructs a probability concentrated on the original Borel set, with an r^p bound for all ball centres. No finiteness or sigma-finiteness of its p-dimensional Hausdorff measure is assumed. The proof first establishes strong subadditivity and capacitability of a binary net, extracts a compact positive-capacity code, builds finite endpoint-cell flows, passes to their common weak limit and pushes forward. [Nonlinear](../../formal/ConditionalPowers/OriginalGrassmannSourceLaw.lean), [affine](../../formal/ConditionalPowers/OriginalAffineSourceLaw.lean) and [compact-image approximant](../../formal/ConditionalPowers/OriginalApproximantSourceLaw.lean) entry points no longer require a Frostman oracle. The separate ambient Section 2 inputs, analytic zero-set nullity and Section 7 source-approximation input are not removed in this increment.

**Sharp compact source examples (Theorems 1.1 and 1.2).** [OriginalSharpIndices.noninteger](../../formal/ConditionalPowers/OriginalSharpIndices.lean) has no external dimension theorem: for every noninteger k<t≤m the actual uniform cube times the two-end Cantor law is exact dimensional t, its compact carrier has dimension t, and the explicit failing Schubert locus has codimension exactly ceil(t)−k in the ambient gap metric. Every plane there has both null intrinsic volume and a non-absolutely-continuous projected law. For integer t the fixed GaussianPins 169-map system gives a compact null line projection; [OriginalGPDarkLaw.source](../../formal/ConditionalPowers/OriginalGPDarkLaw.lean) proves the source exact-dimensional with exponent log(169)/log(125)>1 from genuine cylinder masses and separation. The version in OriginalSharpPaper uses the following Section 2 input on this example, namely its exact attained projection rank-plus-cost formula and invariant tests. The clock has all circle rotations, so [OriginalGPRotations.formula](../../formal/ConditionalPowers/OriginalGPRotations.lean) forces every projected label to be one and needs no separate omnidirectional projection-dimension hypothesis. [OriginalSharpPaper.projection and star](../../formal/ConditionalPowers/OriginalSharpPaper.lean) include integer projections and the compact endpoint example of dimension k where every actual mixed k-arm star, for every tuple of pins, has zero output volume. This is not an unconditional formalization of the upstream rank formula or of the general positive theorem.

**Original finite graph law and set conclusions.** [OriginalGeometricGraph.measure and sets](../../formal/ConditionalPowers/OriginalGeometricGraph.lean) use a real ordered graph: each new vertex records an injection of earlier neighbors, one genuine norm or dot per edge and their count bound. Single-star source certificates contain actual finite positive letter laws, similarities, analytic images, open restrictions, the source projection/grid/rank formula and scalar analytic nullity; they do not contain star transversality, output AC, or conditional dimensions. The [actual star](../../formal/ConditionalPowers/OriginalPhysicalStarLaw.lean) derives the true independent geometric marginal and changes squared norms back to real lengths even at zero for the AC and posterior assertions. In the set theorem the class input is compactly carried exact-dimensional approximants of dimensions tending to t and a countable upper-box piece cover. The [endpoint obstruction](../../formal/ConditionalPowers/OriginalStarEndpoint.lean) proves that a positive source on a Haar-null k-dimensional-coordinate model cannot give a density for Lipschitz k-output stars. It does not construct the external GP example. [OriginalPhysicalLengthStar.pieces](../../formal/ConditionalPowers/OriginalPhysicalLengthStar.lean) proves piecewise regularity for true, unsquared lengths and dot products directly in Euclidean output coordinates. Off collisions rescale each squared row by 1/(2N); derivative correction terms vanish on the tested kernel. The Fourier conclusion now applies to the actual unsquared map and each original whole source cylinder. The lower inequality for the joint rank-plus-cost minimum is explicit here. [OriginalAnalyticNormInput.normEdge](../../formal/ConditionalPowers/OriginalAnalyticNormInput.lean) obtains the Lipschitz constant and squared derivative of a positive seminorm from its off-zero analyticity, without asking for derivative data at collisions.

**Generic stars and the non-independent graph posterior.** [The generic star test](../../formal/ConditionalPowers/OriginalSingleStarGeneric.lean) proves the joint rank tests, strictness and independent differential motion, with the analytic patch and rank-plus-cost source inputs stated explicitly. For a new vertex, the [actual base posterior](../../formal/ConditionalPowers/OriginalGraphBasePosterior.lean) is absolutely continuous relative to the old base conditional. A single [measurable vertical kernel](../../formal/ConditionalPowers/OriginalGraphVerticalKernel.lean) gives the genuine star conditionals. Borel uniform rational-power pieces and [small-ball estimates](../../formal/ConditionalPowers/OriginalGraphJointLower.lean) give additive lower local dimension for the true [joint graph posterior](../../formal/ConditionalPowers/OriginalGraphInductionStep.lean), not a presumed product of conditional measures. These statements do not yet give the full graph from original Section 2 or the sharp examples.

**The generic star law on its strict source orbit.** [The physical matrix window](../../formal/ConditionalPowers/OriginalPinPhysicalNeighborhood.lean) is chosen after seeing the true pin-law tube exponent, constant and bounded-matrix radius. Strictness is imposed on the centre orbit only, not on every nearby base. [Separated star derivatives](../../formal/ConditionalPowers/OriginalStarRectangle.lean) make a true transverse rectangle: an outside row is witnessed on the evolving kernel and its single pin direction leaves the other rows unchanged identically. The [point theorem](../../formal/ConditionalPowers/OriginalStarSourceTest.lean) then chooses its whole central prefix and open pin neighborhood. The [countable global pass](../../formal/ConditionalPowers/OriginalStarParamLaw.lean) gives the sum of original regular cylinder laws and the actual source and image disintegrations of dimensions r−s and t−s, assuming the stated almost-everywhere joint differential and generic strictness inputs. It does not assert those inputs for every original edge, graph assembly, smooth output change or sharpness.

**Theorem 1.2: genuine pin stopping, Fourier gain and the one-scale test.** The [first-stop law](../../formal/ConditionalPowers/OriginalPinFirstStop.lean) re-centres the original pin cylinders at actual points in a parameter patch without renormalising or changing their masses. The [raw-band passage](../../formal/ConditionalPowers/OriginalPinCompactBand.lean) keeps an actual orthogonal projection for every observed frequency and selects the bounded-matrix radius and tube power before the word and scale. [Coded pin windows](../../formal/ConditionalPowers/OriginalPinCodedBand.lean) sum the resulting estimates against the true Bernoulli weights. [The nonlinear central test](../../formal/ConditionalPowers/OriginalPinCellTest.lean) holds on a compact strict and transverse rectangle for almost every original pin; one small rational scale works. The reusable raw-band input is supplied by the [original physical proposition](../../formal/ConditionalPowers/OriginalPinPhysicalSource.lean). A covering of the generic joint star set by such rectangles, the passage to all graph edges and their actual conditional dimensions, smooth unsquaring, the set conclusions and sharpness are not asserted here.

**Theorem 1.1: the affine whole law and the original projected-set assertions.** For an affine map on the whole source the [empty-prefix proof](../../formal/ConditionalPowers/OriginalAffineGrassmann.lean) gives one regular density for the actual orthogonal projection, including individual L1+epsilon and the translation power. For the set, [one compactly carried probability](../../formal/ConditionalPowers/OriginalProjectionFibres.lean) gives positive volume and the Lebesgue essential lower bound through its actual disintegration. [Intrinsic coarea](../../formal/ConditionalPowers/OriginalPlaneCoarea.lean) gives the opposite bound in the very same plane. The [measure-to-set theorem](../../formal/ConditionalPowers/OriginalHausdorffProjection.lean) passes to a tail of independent compact approximants, retaining both the rounded Schubert bound and the Borel remainder of dimension at most b-q. Its [individual measure input](../../formal/ConditionalPowers/OriginalProjectedApproximant.lean) is supplied by our global theorem with all of its source hypotheses, not by a positive-volume or slicing assumption. The cited Section 7 compact approximation with unchanged generic rank, Section 2 source facts, analytic nullity and Borel Frostman extraction are not being certified here.

The [projected-set statement](ProjectedSetStatement.lean) also permits a
positive-mass Borel subset of the set in each approximating model. The
[slicing argument](SetProjections.md) takes the essential supremum for
intrinsic volume restricted to the actual projection. It uses the same
exceptional set for the entire sequence of dimensions.

**Theorem 1.2: simultaneous actual pin rank and transverse differential, and the original pin laws.** The [rank proof](../../formal/ConditionalPowers/OriginalPinRankAE.lean) and [motion proof](../../formal/ConditionalPowers/OriginalStarPatchMotion.lean) use independent analytic nullity, patchwise affine spanning and the actual differential at each pin, including the other unchanged rows at the same tuple. The [source-specific star tube](../../formal/ConditionalPowers/OriginalIndependentStarCap.lean) chooses the power from independent full-affine invariant pin laws before the chart or scale. The eleven pin slab modules use [invariant support](../../formal/ProductFibres/InvariantSupport.lean) for the original laws. The unrestricted coding theorem handles actual positive Bernoulli addresses. This does not claim that the stopped pin family already satisfies the whole finite-list test, or prove smooth unsquaring, conditional dimension for graphs, the set assertions or sharpness.

**Theorem 1.1(1), full Grassmannian nonlinear measure assertion.** [Global theorem](../../formal/ConditionalPowers/OriginalGrassmannMeasure.lean) now treats any actual orthogonal projection, including the density on its plane and both disintegrations. A finite pivot atlas covers every plane and is Lipschitz in the projector gap. The rank-cost inequality is retained at the chosen source witnesses, so the exceptions are entire Schubert varieties with the rounded bound, not just their chart traces. Borel hulls preserve the smaller remainder bound. Linear changes of output preserve the same regular true-cylinder summands and relabel both regular conditional probabilities. The paper's cited source rank, dimension, analytic-nullity and Borel Frostman inputs are explicit. This is not the affine whole-law improvement, set/slice or sharpness theorem, or the pinned and graph assertions.

### Intermediate arguments

The notes below describe each component at the stage where it was proved.
Where they discuss work then outstanding, see [current coverage](COVERAGE.md)
and the assembled statements above for subsequent deductions.

**Theorem 1.1(1): ordinary matrix-chart, nonlinear measure conclusion.** [Actual chart law](../../formal/ConditionalPowers/OriginalChartProjectionLaw.lean) concludes a sum of regular true source-cylinder laws and both exact conditional dimensions. It excludes a countable Schubert union with the original rounded bound and a Borel remainder of dimension at most b−r+k. Its [strict pair](../../formal/ConditionalPowers/OriginalStrictPairTest.lean) creates the local parameter ball and a real open source cylinder from one original differential. [The exceptional-set proof](../../formal/ConditionalPowers/OriginalChartExceptionalTest.lean) gets the strict pairs from the attained source formula and analytic scalar zero sets, and tests the actual Borel failure set by Frostman measures. The paper's cited source projection, rank formula, exact-dimensionality, analytic zero-set, and Borel Frostman existence inputs are explicit. No global Grassmann statement, affine endpoint, set/slice application, sharpness or graph theorem is claimed here.

**Strictness only on the central orbit.** The [nonlinear window criterion](../../formal/ConditionalPowers/OriginalStrictCoreTest.lean) allows the compact constant-rank data to be larger than the strictly tested core. The window neighborhood and physical tube constants are chosen before any parameter restriction. [Rank localization](../../formal/ConditionalPowers/OriginalProjectionRectangle.lean) produces the compact rectangle from an actual maximal-rank point and the compact surjective stopping family, and shrinks again for any open neighborhood of the central orbit. [Point transfer](../../formal/ConditionalPowers/OriginalPointTransfer.lean) extracts countably many successful parameter/source rectangles and gives the two exact conditional dimensions and a sum of actual regular cylinder laws. The literal rational test is Borel, including its existential real prefactors. Neither a global exceptional-set theorem nor the set or graph conclusions are asserted here.

**Theorem 1.1: actual Schubert rank obstructions.** [Row-rank charts](../../formal/ConditionalPowers/OriginalDeterminantalDimension.lean) select pivots from the given rows and cover every stratum by finite smooth parameterizations, including degenerate rank. [The Grassmann chart bound](../../formal/ConditionalPowers/OriginalSchubertChart.lean) quotients by the horizontal part of an arbitrary fixed source plane and proves surjectivity of the remaining affine matrix variations, yielding the original (k−u)(v−u) codimension. [The countable union](../../formal/ConditionalPowers/OriginalSchubertExceptions.lean) gives the integer-rounded Hausdorff bound using the actual rank-plus-cost formula, without an assumed Schubert dimension. No global exceptional-set, set-projection, sharpness or graph theorem is asserted here.

**Theorem 1.2, actual pinned-star row and tube calculations.** [Analytic star rows](../../formal/ConditionalPowers/OriginalAnalyticStarRows.lean) prove that the differences of the original rows on each single open pin patch span precisely the dual row space of the central differential, both for dot products and for squared norms. The norm-edge proof uses the proved analytic continuation along curves through a zero. The [uniform star tube](../../formal/ConditionalPowers/OriginalStarUniformTube.lean) starts from actual row variation outside the current row space. It proves a uniform transverse differential lower bound on compact framed patches and the nonlinear tube estimate on a rescaled pin-source law from original one-dimensional slab bounds and ordinary quadratic Taylor control. There is no assumed singular value or ball cap. The crucial almost-everywhere row-motion assertion for the product of the pin laws and the successive-vertex disintegration, set passage and sharpness conclusions are not yet proved.

**Theorem 1.1: original local projection criterion on each compact strict chart.** The [original finite-list test](../../formal/ConditionalPowers/OriginalPlaneLocalTest.lean) now follows for almost every parameter of the original Frostman law on the chart. This theorem proves the *nonlinear* criterion of Lemma 5.1, with arbitrary exponent threshold, actual positive source rectangles and unrestricted conditional source words. The input comprises local differentiability/derivative bounds, compact rank/strict charts and the explicit cited projection-source results, not a transverse ball bound, local integrated band, or successful stop. The auxiliary [frequency budget and selection](../../formal/ConditionalPowers/OriginalOuterScales.lean) handles all large dyadic frequencies with one finite rational list. Independently the [analytic rank result](../../formal/ConditionalPowers/OriginalAnalyticRankTests.lean) derives countable simultaneous maximality using the cited scalar analytic zero-set nullity. This does not yet prove the Hausdorff dimension of the exceptional parameter set, global cover and set/sharpness statements.

**Theorem 1.1: actual local quantitative estimates, not the global exceptional-set theorem.** On compact rank/strictness charts, the [physical window theorem](../../formal/ConditionalPowers/OriginalPlanePhysicalWindows.lean) starts with an original Frostman law and the coded product and outputs the integral of the original moving projection against each parameter window law. It applies the checked raw version of 4.2, not a supplied gain. For every positive original restricted source word, the [nonlinear Taylor comparison](../../formal/ConditionalPowers/OriginalWitnessTaylor.lean) is centered at an actual coded address in that rectangle and uses the true stopped frame, original transfer kernel and exact inner frequency. Its error is a decaying outer power for every eligible stop. [Word costs](../../formal/ConditionalPowers/OriginalWordCost.lean) have their actual weights and a finite uniform bound. [Window selection](../../formal/ConditionalPowers/OriginalWindowCriterion.lean) first sums over these words and then picks a parameter-dependent stop at all large dyadic frequencies; its per-window cost estimate is a separate premise. Original analytic generic-rank/nullity, Schubert exceptional sets, their required rectangle-cover passage, set assertions and sharpness are not claimed here.

**Theorem 1.1, actual parameter test on Grassmann charts (not the global theorem).** The [full parameter-window bridge](../../formal/ConditionalPowers/OriginalPlaneWindowInput.lean) works on compact subsets of the chart with constant original differential rank, surjective base observation and frequencies away from zero. Its rank hypotheses concern those original maps, not the operator being tested. The cylinder's matrix perturbation is the actual rescaled parameter displacement composed with the last rows of the source differential. A single genuine orthonormal projection is selected before all the frequencies and all ball centers; the law is a bounded raw subprobability. The residual and all windows are from the original Frostman decomposition. No projected cap, positive singular value, orthogonal chart, extra normalization, or parameter density is an input.

The [rank gate](../../formal/ConditionalPowers/OriginalAttainedStrictness.lean) verifies strictness from the paper's attained rank-plus-cost formula. The [rank calculation](../../formal/ConditionalPowers/OriginalGrassmannOperator.lean), [moving projection](../../formal/ConditionalPowers/OriginalMovingProjection.lean) and [fixed-rank lifting estimate](../../formal/ConditionalPowers/OriginalFixedRankLift.lean) yield a uniform bounded-number affine tube cover at width M^-2 even for targets outside the operator image. The [rational scale choice](../../formal/ConditionalPowers/OriginalRationalWindows.lean) works below any prescribed threshold. The global exceptional-set, endpoint transfer, set/slice and sharpness assertions, and the different pinned-star test, are not consequences of this calculation alone.

**Original Proposition 4.2 (physical gain at strict centers).** The [raw bounded-matrix statement](../../formal/ConditionalPowers/OriginalRawPhysicalBand.lean) constructs a single open neighborhood and constants before both the selected center and scale. The first dimension tolerance is chosen after the uniform strict joint-row margin; the tail loss is chosen only after the source has fixed the copy count. The proof takes the actual whole-word deletion and unrenormalized convolution from Proposition 3.1, constructs the common tail, and restores the missing mass to obtain the band estimate for the actual unrestricted product. Section 2 projection entropy, dimension semicontinuity and frame invariance are explicit cited source inputs. There is no source deletion, convolution cap or tail estimate among the physical theorem's hypotheses.

The sole small-ball premise is the paper's tube on the bounded matrix subprobability. An arbitrary operator-norm-bounded matrix distribution is moved into a Euclidean chart without changing its masses, its observable or its integral. All chart, lattice and enumeration choices are internal. A transverse coordinate witness must preserve the norm of the actual orthogonal projection, so the zero operator cannot stand in for a nonzero kernel. The bound transfers to the ambient orthogonal projection at exactly the same radius and constant.

The two original projection and graph/pin theorems are not yet claimed. Their distinct parameter tube checks and application-specific statements remain recorded in the coverage table.

**Original Proposition 3.1 (conditional powers).** The [full statement](../../formal/ConditionalPowers/OriginalFullPower.lean) chooses the permitted base dimension loss before the compact family. One copy count, deletion rate and pair of constants then work for all its projections and all scales. The deleted set consists of complete terminal words, chosen before the test ball. In every cell the original mass is used in the denominator and the survivors are not renormalized. The conclusion is the actual unnormalized convolution ball estimate with exponent minus codimension plus the prescribed loss, in any genuine transverse orthonormal coordinate map.

In detail, the [retained terminal estimate](../../formal/ConditionalPowers/OriginalRetainedEvent.lean) uses original tuple probabilities and original mean increments before deletion. Every retained positive tuple has a favorable full-block offset. Its final possible incomplete step costs at most one count, not one whole block of counts. The last Gaussian majorant is charged only once. Here we use the deterministic diameter at the last stop: the prefactor can depend on the already fixed copy count, but not on scale or the cell. The event is grouped by actual terminal refinements, including overlapping atomic positions and zero-probability labels; no extra factor counts words or cells. The deleted mass is the original product mass of the discarded labels. Section 2 linear entropy and frame invariance remain cited source inputs, not newly formalized projection theorems.

This does not yet record the fully assembled Proposition 4.2 or either main application.

**Original one-block smoothing in Proposition 3.1.** The [independent-copy estimate](../../formal/ConditionalPowers/OriginalGaussianTransition.lean) now constructs the actual update from a fixed terminal cell and ordinary prefix, rather than accepting a covariance lower bound or an abstract stochastic transition. Only realized, positive descendants need the support bound. On each nondeficient participant all true transverse unit rows control the variance of the descendant conditional mean. The Gaussian rate and per-step constant are uniform before the block length and copy count are chosen. The [weighted row](../../formal/ConditionalPowers/OriginalWeightedPotential.lean) gives the inequality on the unnormalized probabilities of the actual tuple of child words, around their actual updated barycenters, including zero-mass parents. The per-block loss is below the required exponent budget.

Lemma 3.2 is unchanged. This completes the genuine one-block smoothing estimate, not the multi-offset retained-power assertion of Proposition 3.1, the physical band gain, or the projection/graph applications.

**Original Lemma 3.2 (few deficient nodes).** The [full theorem](../../formal/ConditionalPowers/OriginalFewHistories.lean) starts from the two strict dimension inequalities and the same explicit cited inputs as Lemma 2.1. For every compact family and every valid small choice of the paper's counting parameters, it chooses one block length, exponent and constant before the terminal scale. The returned set consists of whole original terminal prefixes. Deficiency is tested under the *original*, doubly conditioned law for the terminal floor cell and current ordinary stopping word, using every unit vector in the actual moving kernel and every real slab center. The [two geometric marks](../../formal/ConditionalPowers/OriginalPairedRows.lean) are fixed at the parent before selecting the final cell or witness. A child passes when a single actual continuation meets both tests, not when its two marginal constraints are separately feasible. The miss error is averaged under original cell probabilities at no cardinality cost. Only the three-charge counting argument pays for the number of realizable terminal cells; it does not count the alphabet of syntactically padded words. The last incomplete time block is absorbed into a uniform prefactor.

This closes the deletion part of Proposition 3.1. Its retained convolution still needs the independent-copy smoothing argument on the actual conditional laws, not just the abstract Gaussian transition and offset estimates. Proposition 4.2 and the projection/graph applications are not marked complete.

**Original Lemma 2.1 (simultaneous caps after every past).** From the cited uniform entropy for the *unconditional* projections of the coded product and frame invariance, the [all-past theorem](../../formal/ConditionalPowers/OriginalSimultaneousCaps.lean) proves the source statement on actual conditional probabilities. The frame-compactness proof shows a uniform lower singular bound, so closing in ambient operator space adds no singular operator. Pull a common dominated coded measure back to the original addresses by its density. Discard each entire child on which less than half of the mass survives. The discarded original probability is at most twice the missing mass. All continuations (and the translation) of a surviving delayed child lie within the same enlarged ball, so its original mass costs at most twice the surviving mass. A fixed unit net pays any radius factor *after* the same deletion. Durations may be arbitrarily short compared with the incurred overshoots. The proof neither assumes injective coding nor replaces a real conditional stop with a stationary clock. We explicitly isolate the paper's cited entropy and dimension-invariance theorems; neither is a new Lean axiom or proved by this implication.

**Proposition 4.2, remaining source input.** The [physical estimate](../../formal/ConditionalPowers/StrictTailPhysicalBand.lean) constructs its own original framed tail, [including the Euclidean norm and exact missing mass](../../formal/ConditionalPowers/OriginalFramedTail.lean), on a single neighborhood of the compact set of full-dimensional centers. The caller no longer supplies a tail measure, its rate, or its ball caps. In addition to the paper's stated parameter-tube bound and cited source inputs, the outstanding premise is the conditional-prefix convolution cap with small original deletion (Proposition 3.1). The full band proposition and the two main applications are not marked complete.

**Orthogonal-chart review fix.** The returned chart now exposes its norm bound and its exact equality to the true orthogonal-kernel projection norm on every input. The stronger physical theorem tests both the tube and prefix convolution in the original orthogonal projection. The [same-radius change of chart](../../formal/ConditionalPowers/OrthogonalChartBalls.lean) projects any target center onto the chart range, then pulls it back. Neither a larger radius nor a worse constant is needed.

**Lemma 2.1, common tail with empty initial past.** The [compact-family theorem](../../formal/ConditionalPowers/CompactSourceCap.lean) constructs a common submeasure of the unrestricted coded product, at every real scale M ≥ 1. The deleted original probability is at most C M^{-γ}; after *any* map in the compact family, every ball of radius D/M has mass at most C′ M^{-s}. This is from a uniform original fresh-block grid entropy bound with slope greater than s, in the actual incoming frames. The proof constructs the true transition law, compares stopped labels with genuine fresh-product observations, bounds predictable information fluctuations, discards complete original histories, and pays the gap between a geometric block time and log M. It does not assume a cap, conditioning certificate, stochastic row or mean at a node. This earlier no-past theorem is now used in the all-past implication above.

[Original theorem-by-theorem coverage, including dependencies and missing links](COVERAGE.md).

**Proposition 4.2: the geometric and physical implication.** The [compact-family result](../../formal/ConditionalPowers/CompactPhysicalBand.lean) uses the true uncut Bernoulli product, the original floor cells and weights, and the actual transverse projection of the adjoint matrix acting on the frequency. From the two positive source restrictions, their ball caps and the parameter tube bound, it obtains power decay with one constant for an OPEN neighborhood of the compact family of surjections. The exponent is the minimum of the two positive deletion rates and the physical band rate. [Uniform orthogonal kernel coordinates](../../formal/ConditionalPowers/CompactKernelFrame.lean) have a fixed target dimension even while the center varies; [incidence compactness](../../formal/ConditionalPowers/MovingStrictDirections.lean) orders the gaps without claiming that a global continuous basis exists. The cutoff, support radius and derivative bounds are constructed, not assumed of singular parameter laws. Parameter laws use bounded linear matrix coordinates normalized into radius 1/4; [a fixed rescaling](../../formal/ConditionalPowers/ParameterChartCutoff.lean) handles any bounded chart. This intermediate result assumes both source restrictions; the stronger result above supplies the tail from strict dimension.

**Proposition 4.2: uniform physical band estimate once the caps have been produced.** The [source decomposition](../../formal/ConditionalPowers/StoppedAffineProduct.lean) uses the actual independent self-similar product, its original stopping probabilities at `log M`, the true translations, and the normalized affine frames. The [positive cell/deletion identity](../../formal/ConditionalPowers/StoppedDoubleDeletion.lean) divides by the original cell mass, not the retained mass, and accounts separately for two losses: discarded prefixes and the missing part of the common tail. In particular [averaging all the actual cells](../../formal/ConditionalPowers/OriginalStoppedAverage.lean) costs their original masses, never their number. The [uniform cap-to-band theorem](../../formal/ConditionalPowers/OriginalMixtureDecay.lean) selects its constant before the finite set of prefixes, cells, parameters, and scale. With the prefix convolution, tail, and parameter tube caps, it proves physical decay with exponent `min(1, β/4)`, plus precisely the two omitted masses times the kernel L¹ norm. This includes identically zero cells. The [order of neighborhood choices](../../formal/ConditionalPowers/StrictNeighborhood.lean) separates the transverse dimension gap used to fix the convolution power from the smaller loss for the tail. The existence of the deletions and caps from *strictness in the original source model*, their geometric specialization and the final projection/graph applications are still outstanding. No unconditional proof of Proposition 4.2 is claimed.

**Original Lemma 5.1 (cylinder transfer): complete.** The [geometric statement](../../formal/ConditionalPowers/OriginalTransferFull.lean) starts with contraction codings of the independent Bernoulli arms and a [finite rational list test](../../formal/ConditionalPowers/PhysicalSimilarityCriterion.lean) for the complex Schwartz band differences of the actual word similarities. At a frequency one chooses a single scale for the entire weighted sum. Covers, lists and constants can vary with the requested reciprocal exponent and with the prefix. The regular pieces are whole cylinders with their original masses. The two conditional measures are actual disintegrations: for the observed law the fibre dimension is `dim ρ − k`; for the open-domain restriction of the product law it is `dim μ − k`. Exact dimensionality of those two input laws is a source result, not exact dimensionality of either conditional. The maps are only locally Lipschitz on the stated open domains; neither global Lipschitz constants nor a positive-mass conditioning domain are assumed. A successful empty prefix gives a single regular density. This is the transfer implication in the paper: it does not establish its finite-list premise for strict projection or graph parameters.

**Density and stopped-tail estimates used in the transfer.** The
[finite-list criterion](../../formal/ConditionalPowers/CylinderGain.lean) uses a single
relative scale after summing all actual stopped word laws at a fixed dyadic frequency.
The [density theorem](../../formal/ConditionalPowers/WholeCylinderDensity.lean) replaces
an almost-everywhere covering by a countable disjoint covering with entire coding
cylinders. Each summand has a genuine integrable density, a positive power translation
modulus and some L^(1+ε) integrability. The empty-prefix case gives one such density
for the whole law. The [normalized cutoff estimate](../../formal/ConditionalPowers/StoppedCutoffs.lean)
constructs the actual stopped densities together with summable probability-weighted L¹ errors
and a uniform exponential bound on their smooth approximations, including early scales.
These conclusions assume the finite-list gain; they do not supply Proposition 4.2 or
by themselves prove the conditional dimension or the main geometric applications.

**Original Lemma 6.1 (parameter windows): complete.** The [statement and proof](../../formal/ConditionalPowers/OriginalParameterWindows.lean) start from a Borel probability on Euclidean space, bounded support, and the original small-radius Frostman estimate. For every real first scale at least 2 one gets an exact sum of positive weights times subprobabilities on half-open grid cells, plus a measurable remainder of mass at most `K M^(-c)`. The number of successive squaring scales, `c` and `K` are chosen before `M`; total weight is at most the number of scales. Every piece simultaneously satisfies the stated bound for **all** affine codimension-q planes. The proof covers truncated tubes in the intrinsic rank of the affine direction, counts actual fine grid labels without nesting, and iterates arbitrary measurable remaining cells; it does not assume a discrete parameter law, a covering oracle or an estimate for the remainder.

The window and transfer lemmas do not by themselves prove Proposition 4.2 for the model, or either main application.

A finite countable mixture of finite exact-dimensional measures of the same
dimension is now checked for actual ball local dimension, including arbitrary
positive finite weights. This generalizes the local-dimension argument
for countably many parts in Section 5 and verifies the conditional-mixture
principle invoked explicitly in #159. The
existence and lower dimension estimates for the paper’s conditional laws
are not asserted by the mixture result.

**Integrated slicing and the final dimension comparison.** The
[independent slicing statements](SlicingStatement.lean) prove the entire
upper Hausdorff dimension bound for almost every output of an arbitrary
locally Lipschitz map on a set, including finite lists of mixed norm
distances and inner products with any fixed tuple of pins. The proof
sums the Lebesgue volumes of images of Hausdorff covers; it does not
require the original set to be measurable or to have an upper box
dimension bound. For the graph formula the proof also verifies the
configuration-space upper bound from uniform upper box covers on
countably many pieces, yielding the exact set-side upper bound
$n t-e$ under that paper input. It also proves the matching essential lower bound
*from* nonzero absolutely continuous approximating laws whose
conditional measures on the fibres have the indicated local dimensions.
Those measures and their dimension formulas are hypotheses of the
comparison, not outputs of this Lean addition.

**Regularity from dyadic band bounds.** The independent
[band regularity statement](BandRegularityStatement.lean) starts from
the dyadic estimates in Section 5: geometric decay in `L¹`, control of
`L∞`, a translation estimate for the smoothed laws, and weak convergence.
It checks that the limit measure has a single `L¹` density with a power
modulus for translations and some higher integrability
`L^(1+ε)`. The approximations and differences may be signed. The Fourier
and geometric estimates providing these inputs in the paper, and the
subsequent exact conditional dimensions, are not supplied here.

**Two further steps of the conditional-dimension proof.** Given the
cylinder pushforward densities, uniform low-pass bounds, and a summable
weighted L¹ error, Lean proves that almost every address eventually
satisfies the required high-density cutoff at its own prefix. A
geometric bound on the aggregated band errors above the cutoffs
implies this summability. Lean separately proves that a bound on the
conditional ball masses of the form `Cr⁻ˢ μ(B(z,C′r))` transfers
source local dimension `t` to conditional lower slope at least `t-s`.
The measure differentiation step now transfers lower slopes from
the countable restrictions to their original measure. A dyadic-cover
theorem proves the upper slope when the light-mass thresholds times
the numbers of covering balls are summable. Together these give the
exact local dimension for an actual finite measure from the stated
countable-restriction and cover hypotheses. These results do not supply
the stopped-cylinder refinement estimate, the disintegration, or
the hypotheses for its conditional measures. For the upper argument,
the ordinary Lipschitz source covers now give the summable fibre
covers for Lebesgue-almost every output by integrating the counting
functions, and therefore for an absolutely continuous observation
law. The source covers are now also obtained by maximal
separated packing from the exact source dimension, on a countable
family of measurable full-mass pieces. For a globally Lipschitz
observation with absolutely continuous observation law and finite
conditional laws satisfying the disintegration and fibre identities,
Lean proves the upper local-dimension bound for those actual laws.
The Fourier/geometric production of the absolutely continuous law
and the model-specific conditional lower bound still remain.

**Actual disintegration and its stopped-prefix bound.** Lean uses the
regular conditional law on the coding space, identifies each eligible
cylinder's conditional mass with the ratio of its pushforward density
to the observation density, and transports an eventual bound from the
original address law to almost every conditioned address. A finite
partition argument verifies the manuscript's bound for the pushforward
of each good address piece in the enlarged source ball. This works
without injectivity of the coding map. The density and tail estimates
that enter these results are still hypotheses.

**Exact local dimension from the cylinder L¹ input.** The paper's
stopped-cylinder L¹ tail and uniform low-pass bounds now imply exact
local dimension `t-k` for almost every actual conditional law with a
Lipschitz observation on an exact-dimensional source image. The proof
turns the discrete ball bounds into continuous-radius bounds, transfers
each image submeasure back to the entire fibre by differentiation, and
matches the actual upper local slope. The checked theorem takes the
observation density, stopped-cylinder densities, shrinking cylinder
diameters and the weighted L¹ bounds as inputs, not as conclusions.
The analytic method that obtains those inputs from parameter tubes
and the Fourier estimate has not been formalized end to end.

**Transfer from weighted band control.** A weighted fine-cylinder band
decomposition bounds the coarse-cylinder L¹ norm after refinement.
A telescoping smoothing sequence then bounds each cutoff error by the
remaining band tail; Lean interchanges the weighted finite-cylinder
sum with the frequency sum. Thus aggregate geometric band control
gives summability of the weighted cutoff errors used above, without
paying for the number of cylinder cells. This does not establish the
analytic refinement identities or the band's decay for the original
conditional convolution model.

**Parameter-window and Taylor error steps.** Positive window
weights and a bound on omitted mass yield a geometric average bound
for the pointwise minimum over eligible stops. This minimum is
measurable and attained for each parameter, and Markov plus
Borel--Cantelli gives an eventual successful stop almost everywhere.
Lean also checks the quadratic affine-linearization error on the
actual cylinder and its transfer through a band kernel with an L¹
translation bound. This gives the smoothing loss appearing next to the
linearized Fourier term; the latter estimate remains independent.

**Transverse Fourier operator.** With a finite law of prefixes and
the actual integrated target subprobability, Lean checks the
large-amplitude truncation and the passage from high moments back to
the L² estimate. Raising a weighted character amplitude to a power
is verified on the actual independent tuples. The expansion and the
quadratic integral produce the positive pair energy of the original
unweighted probabilities, including when distinct tuples have equal
positions. The Gaussian majorant is now checked on the actual
Lebesgue frequency ball. Its inverse kernel is explicit and positive,
its dyadic decay is combined with a finite Euclidean ball-packing
estimate, and the ball-energy inequality uses the small-ball cap of
the exact unweighted convolution law, with coincident tuple positions
counted by their total mass. The passage from this Lebesgue frequency
bound to a Frostman-style target has an actual continuous proof in
Lean. A compact smooth cutoff yields a Schwartz kernel whose Fourier
transform is one on a chosen physical ball. This kernel reproduces
each finite amplitude; weighted Cauchy–Schwarz and Tonelli control the
actual target integral by the Lebesgue ball term and an exterior error
decaying at every prescribed power. The bound uses the unit-scale
target ball cap, accounts for support almost everywhere, and requires
neither an assumed sampling estimate nor an atomic target.
[The joint bound](../../formal/ConditionalPowers/BothCaps.lean) now
combines both ball caps on the same powered amplitude. The
[exact rescaling](../../formal/ConditionalPowers/ScaleConstants.lean)
identifies the Gaussian dimensional factor and fixed cutoff and decay
ratios; the source and target powers multiply to the expected
`M^(η−α)`, with a separate arbitrary-order exterior error. This
does not establish the caps uniformly for the conditional model.
Given those caps at their stated scales, the
[uniform band estimate](../../formal/ConditionalPowers/UniformScale.lean)
now bounds the high moment by a finite `D M^(η−α) + T M^(-k)`.
Both coefficients are chosen before the scale, law, amplitude,
support tuple and exponents; they depend only on the fixed cap
constants, cutoff radius and Schwartz kernel. A sufficiently large
constant physical cap multiplier is always available.
[The transverse Fourier operator lemma](../../formal/ConditionalPowers/TransverseOperator.lean)
is now formalized at its original physical scale. It assumes exactly
the two radius-`M⁻¹` small-ball estimates, arbitrary bounded prefix
positions, and the actual source and target subprobabilities. Lean
enlarges the source cap, changes variables in the target, chooses a
fixed reproducing cutoff for the bounded convolution support, absorbs
the exterior error, and proves the weighted L² estimate with
`β=(α−η)/(2p)` for arbitrary amplitudes. This checks the lemma, not
the subsequent band proposition.
[Parameter-mode summation](../../formal/ConditionalPowers/BandModes.lean)
checks its final step: with the pointwise operator bound and the
square-integrable coefficient bounds, the common unit-modulus
parameter phase does not affect each mode, Fubini integrates the
estimate over the frequency/parameter product law, and countable
L² norm summation preserves the gain whenever the coefficient
square-root budgets are summable. The [weighted tail estimate](../../formal/ConditionalPowers/ObservedGaussian.lean)
now supplies the uniform Fourier energy bound for actual observed
finite laws and bounded weights on their source, including weights
varying within a single observed fibre. Its mass cap is stable
under a bounded `O(M⁻¹)` observation change at fixed cost.
The [coefficient and localization lemmas](../../formal/ConditionalPowers/LocalizedTail.lean)
now prove the exterior L¹ bound for the actual smoothed and dilated law,
including the Haar change of scale and arbitrarily high Schwartz tail
decay. For a linearly varying observation, Lean differentiates the
actual integral to every order, producing the powers of the phase
slope as weights on the original source; a bounded scaled drift
gives a uniform bound on that slope. It proves the Fourier
integration-by-parts bound with exact polynomial decay for a Schwartz
amplitude and sums its derivative budgets in outer L². The coefficient
input of size `M^(β/2)` then yields the exact total squared-energy
gain `M^(-β/2)` from the transverse operator's `M^(-β)`.
An arbitrary enumeration of summable actual torus coefficients converges
pointwise to the original continuous amplitude, and the integral over a
box containing a cutoff's support equals its ordinary Fourier coefficient.
For the [actual cell law](../../formal/ConditionalPowers/ScaledBand.lean),
Fourier inversion of the exact characteristic-function product is
proved by Fubini. Its Plancherel equality, the `M^(-k)` cell volume,
and the `M^k` frequency change of variables at bandwidth `M²`
are verified together. The exterior bound has a constant independent
of the cell, measure and scale. The inside bound is a constant times
the square root of the true rescaled Fourier energy, with no remaining
power of `M` from changing coordinates.

The [directional derivative energy](../../formal/ConditionalPowers/ActualDerivativeBand.lean)
now derives a single `O(M^η)` bound from the original small-ball
cap. Each derivative is expanded into finitely many coordinate
monomials before the Gaussian step: only their bounded coefficients
depend on frequency, and the measure weights depend solely on the
source. The [actual multivariable cutoff coefficient](../../formal/ConditionalPowers/ActualCoefficientDecay.lean)
is now constructed from the original law without atomic approximation.
For each derivative order `N`, the squared coefficient energy has the
factor `(1+|w|)^(-2N) M^η`, with a constant uniform in the scale,
observed law and mode. The proof uses the repeated derivative in the
frequency direction, and Fubini on the fixed cutoff support. The
[lattice lemmas](../../formal/ConditionalPowers/LatticeFourier.lean)
prove continuity and periodicity for the localized amplitude, summable
Schwartz coefficients and equality of the periodized and ordinary
coefficients at dual-lattice frequencies. The [coordinate torus](../../formal/ConditionalPowers/ActualTorusSeries.lean)
is now the actual unit torus, with the half-open fundamental cell and
Lebesgue normalization identified explicitly. Its Fourier series
reconstructs the unperiodized amplitude on the reference cell, and
the original observed law wherever the cutoff is one. The [stopped cell](../../formal/ConditionalPowers/StoppedCellPhase.lean)
is the actual pushforward of the nonrenormalized prefix law times
the retained tail. Its exact split into common window, transverse and
affine phases is verified, and the series can be integrated over the
prefix law under a uniform summable envelope. The
[finite-prefix band bound](../../formal/ConditionalPowers/ActualPrefixBand.lean)
applies this series to the original affine observations, pays the
transverse operator constant only once, and produces the exact
`M^(-β/2)` integrated squared energy on an arbitrary frequency
subset of the bounding ball. The coefficient functions are measurable,
bounded, and square-integrable under the actual finite frequency law.
The [transverse pullback](../../formal/ConditionalPowers/PullbackTransverse.lean)
obtains that operator estimate for a parameter pushforward with the
two prescribed small-ball caps, allowing a unit-modulus prefix phase.
The [physical average](../../formal/ConditionalPowers/LocalizedBandAverage.lean)
uses the real measures and a compact Fourier cutoff supported in the
chosen band, without imposing a transverse cap near zero frequency.
The [finite cell kernel](../../formal/ConditionalPowers/FiniteCellBand.lean)
identifies the actual cell characteristic-function modulus with the
transverse sum. The [joint-to-physical passage](../../formal/ConditionalPowers/JointBandToPhysical.lean)
then turns a joint frequency/parameter energy bound for any expression
with that same modulus into the averaged smoothed norm estimate.
[The assembled local estimate](../../formal/ConditionalPowers/ConditionalCellEstimate.lean)
uses the actual finite stopped cell, its affine tail and its parameter
measure to reach the physical averaged bound from the three genuine
small-ball caps (prefix convolution, tail projection, and parameter
tubes). The [cell support lemma](../../formal/ConditionalPowers/CellSupport.lean)
derives the required radius at the original cell center from bounds
on the prefix and tail vectors, and preserves subprobability mass.
The [deletion estimate](../../formal/ConditionalPowers/BandDeletion.lean)
justifies the omitted-mass errors: removing a positive submeasure costs
at most its mass times the scale-invariant kernel L¹ norm.
The stopped-prefix flattening and global model-specific multiscale
argument are not asserted here. The full
conditional convolution, absolute-continuity and dimension theorems
still require the rest of the band and multiscale arguments.

**Conditional prefix bookkeeping and one-block smoothing.**
The checked [history concentration](../../formal/ConditionalPowers/HistoryConcentration.lean)
bounds both marked transitions and missed deficient-node witnesses for
predictable finite tests, including strictly positive numerical
exponents for the manuscript's two thresholds. The original weighted
[final-cell sum](../../formal/ConditionalPowers/HistoryDeletion.lean)
avoids paying the number of possible final cells on the conditional
exception. The [cell count](../../formal/ConditionalPowers/HistoryCounting.lean)
does pay the number of cells, and verifies that the extra transverse
charges absorb it and that one residual block changes only the
constant. The [conditional variance](../../formal/ConditionalPowers/ConditionalVariance.lean)
proof subtracts the residual variation before using the conditional
means. At least half the independent copies then give the
[near-zero Gaussian bound for the actual normalized sum](../../formal/ConditionalPowers/NormalizedCopies.lean).
A [positive low-frequency test](../../formal/ConditionalPowers/LowFrequencyBump.lean)
and a [Gaussian ball inequality](../../formal/ConditionalPowers/CopySmallBall.lean)
give concrete ways to turn those characteristic functions into ball
estimates; the Gaussian multiplier and its dimensional constant are
explicit. The [interpolation calculation](../../formal/ConditionalPowers/GaussianInterpolation.lean)
combines the scalar small-ball and tail inputs without an extra scale
loss. The [actual-copy Gaussian test](../../formal/ConditionalPowers/ActualCopyTest.lean)
now proves the one-block bound for the actual normalized independent
tuple: the copy count supplies a Fourier cutoff, the dimensional
Gaussian calculation controls the frequency integral and its exterior,
and an orthonormal-coordinate Hoeffding bound gives the tail of the
very same measure. The positive shell kernel and interpolation return
the original Gaussian test with the volume gain; without good copies,
the same Gaussian potential holds without the volume factor. The
[cutoff choice](../../formal/ConditionalPowers/CopyCutoffChoice.lean) only
depends on the fixed block resolutions and increment bound. The
[backward iteration](../../formal/ConditionalPowers/OffsetIteration.lean)
uses the true predictable count at a fixed offset, and the
[offset union and rate bounds](../../formal/ConditionalPowers/OffsetRates.lean)
verify how these retained bounds are combined. The connection to the
specific stopped laws and the final uniform convolution cap does not
follow merely from these generic conditional block results.

**The simultaneous label cap.** On the genuine (not necessarily
atomic) input law, [measured grid-label entropy](../../formal/ConditionalPowers/MeasureLabelEntropy.lean)
changes by at most the logarithm of the allowed window size under
bounded label coupling. The [original child distribution](../../formal/ConditionalPowers/LabelSurprise.lean)
has the corresponding expected surprise and a uniform bounded
surprise when each possible child mass has a positive lower bound.
The [ordinary word laws](../../formal/ConditionalPowers/StoppedWordMass.lean)
have exact product weights at a threshold prefix and bounded
duration overshoot. The [grid geometry](../../formal/ConditionalPowers/LabelNetGeometry.lean)
bounds the number of permitted next labels with the past subtracted
using the original map, prior to evaluating the label at the net map.
[The finite simultaneous cap](../../formal/ConditionalPowers/SimultaneousFiniteCap.lean)
deletes one exponentially small part for all net maps, then bounds
the mass hitting a prescribed target without charging for the number
of targets. It assumes the uniform lower bound on each block's
expected information and the prescribed history-dependent geometry.
It does not supply the dimension-to-entropy lower bound for the
full product clocks or the final theorem.

**Conditioned history laws.** The [terminal-cell potential](../../formal/ConditionalPowers/TerminalCellPotential.lean)
is built by following the original finite transition kernel. It yields
the exact conditional transitions and the true final-cell weighting
of missed deficient witnesses. [Conditional centers](../../formal/ConditionalPowers/HistoryMean.lean)
come from the actual terminal expectation, and the
[block variance](../../formal/ConditionalPowers/ConditionedVarianceBlock.lean)
subtracts the real terminal residual variance. The
[product history](../../formal/ConditionalPowers/ProductHistory.lean)
transitions are those of the independently conditioned copies; the
[Gaussian step](../../formal/ConditionalPowers/ActualProductStep.lean)
is an exact bound on their next-block Gaussian potential in the
coordinates used by the backward iteration. The
[retained convolution](../../formal/ConditionalPowers/RetainedCopies.lean)
counts only tuples whose original copies were all retained and does
not renormalize them. These statements still take the geometric
spread/cap inputs at the stopped nodes; they do not claim the complete
source-specific conditional convolution estimate.

**Final-node and weighted-cell estimates.** The
[terminal hit test](../../formal/ConditionalPowers/FinalNodeTest.lean)
bounds the probability for the actual centered residual copies by
the Gaussian potential, without needing a covariance gain at the
last node. The [common offset](../../formal/ConditionalPowers/FavorableResidue.lean)
is selected after fixing a retained tuple. The
[retained power bound](../../formal/ConditionalPowers/RetainedPowerBound.lean)
transfers the fixed-offset backward costs to the original unnormalized
convolution; the number of offsets and the remaining time cost constants
rather than weakening the exponent. The
[weighted cell estimate](../../formal/ConditionalPowers/BandFiniteMixture.lean)
uses the original cell probabilities and charges deleted positive measure
only its mass times the fixed L1 kernel norm, which is dilation invariant.
The parameter integrand is measurable for actual moving pushforwards.
The original source-specific geometric hypotheses of the fixed-offset
estimates and the final projection and graph theorems are not supplied
by these statements.

**Pointwise entropy and fixed windows.** The
[exact-dimension entropy lower bound](../../formal/ConditionalPowers/EntropyLower.lean)
uses the actual probabilities of the coordinatewise floor partition
of a conull bounded box. At a fixed map, it gives any strict slope
below its exact dimension, without treating zero-probability labels
as positive ones. The [shifted grid argument](../../formal/ConditionalPowers/ShiftedEntropy.lean)
proves continuity of the averaged fixed-depth label entropy for
continuous perturbations of the observation and a finite shift law
with atomless coordinate marginals. A unit-cube shift costs at most
k log 2, giving an explicit [continuous minorant](../../formal/ConditionalPowers/GridShiftLoss.lean)
of the unshifted entropy with bounded error. The
[compact-window argument](../../formal/ConditionalPowers/CompactEntropyWindows.lean)
takes the finite cover over block depths and absorbs bounded remainders
once the required uniform Cesaro inputs and block inequalities hold.
The [coarse/fine/prefix chain](../../formal/ConditionalPowers/EntropyBlock.lean)
proves the three-observation entropy inequality before the geometric
overlap costs are inserted.
The source-specific clock-state stationarity and uniform Cesaro inputs
are separate and are not formalized here.

**Actual product-clock entropy block.** The
[independent suffix theorem](../../formal/ConditionalPowers/IndependentSuffix.lean)
is an equality of the genuine infinite product measures, proved on finite
measurable cylinders after fixing a disjoint prefix. Actual
[ordinary stops](../../formal/ConditionalPowers/OrdinaryStop.lean) and
[product stops](../../formal/ConditionalPowers/ProductClockStop.lean)
read the shortest prefixes for real durations; their realized fibers are
exactly those prefix cylinders. The [clock composition argument](../../formal/ConditionalPowers/ClockComposition.lean)
also handles an interval already covered by an earlier residual delay.
The [measured entropy inequality](../../formal/ConditionalPowers/EntropyObservations.lean)
uses the probability of the actual prefix and the conditional tail law.
The [physical grid block](../../formal/ConditionalPowers/BlockGridGeometry.lean)
gives concrete windows for the two coarse ambiguities and the recovered
tail; it assumes the displayed affine split and bounded prefix radius.
This does not assert uniform convergence of the clock-state time
averages or the complete product-clock entropy estimate.

**Clock frames and equilibrium identities.** The
[normalized frame split](../../formal/ConditionalPowers/ClockFrames.lean)
recovers both the actual affine translation and the exact exponential
scale of the residual delay from the realized prefix. The
[reverse word identity](../../formal/ConditionalPowers/ReverseClockWords.lean)
counts precisely the possible real-duration reversed branches. The
[right-invariant equilibrium identity](../../formal/ConditionalPowers/ProductClockEquilibrium.lean)
then proves invariance of the joint survival density under the
concrete sum of right-translated prefix measures, on a right-invariant
reference measure with additive delay maps and the specified branch
translations. It does not presume that the reference measure is a
product. The [time-average residual](../../formal/ConditionalPowers/ClockTimeAverages.lean)
costs at most the two boundary intervals; the
[coupled-clock exceptional time bound](../../formal/ConditionalPowers/ClockCoupling.lean)
counts the short intervals where common letters can give different
stopping prefixes. The [maximal-state and compactness result](../../formal/ConditionalPowers/ClockLimit.lean)
gives uniform convergence once dense reachability and the required
equicontinuity for the actual joint state semigroup are established.
Those geometric inputs and the global projection/graph theorems
remain separate.

**Clock recurrence and admissible last letters.** The
[finite torus lemma](../../formal/ConditionalPowers/ClockRecurrence.lean)
gives arbitrarily late simultaneous, even rounded powers with all
prescribed planar angles close to full turns. The
[compact group recurrence](../../formal/ConditionalPowers/CompactClockRecurrence.lean)
instead uses a joint subsequence of powers and fractional parts.
For the [actual product words](../../formal/ConditionalPowers/ClockReturnWords.lean)
this gives positive words with arbitrarily large time and all letter
counts arbitrarily large, with each arm's normalized duration
arbitrarily close to zero and each ordered rotation arbitrarily close
to identity. No commutation of letters is needed.
[The deep-word closure lemma](../../formal/ConditionalPowers/PositiveClockDensity.lean)
checks the inverse-by-last-letter and closed-generated-group arguments
with their stated closure hypotheses.
[The shortest-prefix criterion](../../formal/ConditionalPowers/LongestLetterStop.lean)
identifies the true cut when the residual is nonnegative and strictly
below the last duration, including the simultaneous perturbation-safe
interior criterion on all arms.
For the [concrete product clock group](../../formal/ConditionalPowers/JointClockSemigroup.lean),
each prescribed letter can be placed last in actual positive returns
and removed without losing arbitrary largeness of the remaining
letter counts. Common shifts with either sign preserve deep
approximation, giving density throughout the closed generated group.
[Dense actual shortest-stop reachability](../../formal/ConditionalPowers/ClockReachable.lean)
appends a maximal-duration letter on each arm and reads the result as
the actual finite prefix of an infinite address. Common shifts show
the strict-interior targets are dense in the closure of the half-open
state space. The [actual independent address law](../../formal/ConditionalPowers/ClockPositiveSupport.lean)
then gives strictly positive mass to every realized finite clock
cylinder, provided each source letter has positive probability. Its
[concrete state law](../../formal/ConditionalPowers/ClockStateLaw.lean)
stays in the compact state space, and the closure of the union of its
supports is exactly that space, with no extra reachability assumption.
The [finite-arm mismatch bound](../../formal/ConditionalPowers/ClockAverageEnvelope.lean)
is uniform after normalizing by time, and the
[time-and-address estimate](../../formal/ConditionalPowers/ClockIntegratedCoupling.lean)
carries that bound to expected observations by Fubini, assuming
integrable observation fields and an observation comparison when
the common letters produce the same stops. The
[joint time-and-address measurability proof](../../formal/ConditionalPowers/ClockTimeMeasurability.lean)
now verifies the actual observation fields, and the
[actual clock equicontinuity argument](../../formal/ConditionalPowers/ClockEquicontinuity.lean)
uses compactness to control left translation on all states after
synchronized words. It gives equicontinuity of the actual Cesaro
averages for continuous ambient observers, uniformly for averaging
times at least one. [Fresh address tails](../../formal/ConditionalPowers/ClockFreshTail.lean)
proves that, conditional on every actual finite stopped-word fibre,
the entire unread address has the original independent product law.
[Actual endpoint concatenation](../../formal/ConditionalPowers/ClockEndpointComposition.lean)
keeps all group factors in chronological order and uses the exact
residual threshold for the second stop. The [concrete Markov
semigroup identity](../../formal/ConditionalPowers/ClockConcreteSemigroup.lean)
now follows for every bounded measurable observation and uses the
actual stopped transition laws, not an independently assumed
semigroup. The product survival density is now normalized against
[an actual right Haar reference](../../formal/ConditionalPowers/ClockCanonicalHaar.lean)
on the closed joint group: the box of nonzero density has finite measure
and a common time shift witnesses a positive-mass relative open set.
The [finite-word stationarity identity](../../formal/ConditionalPowers/ClockHaarStationary.lean)
uses reverse codes for source probabilities but multiplies rotations in
the original chronological order. A separate [clock-window Fubini
theorem](../../formal/ConditionalPowers/ClockAverageFubini.lean) interchanges
averaging the actual observation over time and the initial state.
The [actual shortest-stop cylinder formula](../../formal/ConditionalPowers/ClockActualWordProbability.lean)
now identifies the reversed-word source tests with the real stopping
rule, including equalities and empty words. [Summing the cylinders](../../formal/ConditionalPowers/ClockActualTransport.lean)
gives the same finite transports with no repeated codes. Therefore the
[actual transition kernel preserves the normalized Haar survival law](../../formal/ConditionalPowers/ClockInvariantKernel.lean)
as a probability-measure identity. On the compact state space its
[actual real-time averages](../../formal/ConditionalPowers/ClockCesaroStationarity.lean)
retain the Haar mean and have a fixed-step harmonicity defect at most
2 C s / T for an observer bounded by C. The
[uniform clock limit](../../formal/ConditionalPowers/ClockUniformLimit.lean)
now identifies the limit of these averages, uniformly in the starting
state, with the Haar survival integral for each bounded continuous
ambient observer. This closes the clock equilibrium component, not the
analytic conditional-convolution or geometric endpoints. An auxiliary [compactness
criterion](../../formal/ConditionalPowers/ClockLimitWithoutMean.lean)
isolates which mixed-average identities suffice without presupposing
the stationary mean.

**Other selected arguments.** Lean checks information and weight
bookkeeping on finite histories, the near-zero characteristic function
bound, the common offset and backward iteration, a finite operator
interpolation estimate, tube extraction and window exponents, rank
and codimension calculations, and nonconstancy of the squared-distance
row along an analytic pin patch. See the [assembled statements](COVERAGE.md) for the use of these arguments.

From the repository root:

```sh
lake build ConditionalPowers
lake env leanchecker --fresh ConditionalPowers
lake env lean -t0 -DwarningAsError=true papers/conditional-powers/Audit.lean
lake env lean -t0 -DwarningAsError=true papers/conditional-powers/SlicingStatement.lean
lake env lean -t0 -DwarningAsError=true papers/conditional-powers/BandRegularityStatement.lean
for f in papers/conditional-powers/*Statement.lean; do
  lake env lean -t0 -DwarningAsError=true "$f" || exit 1
done
```
