# Original theorem coverage

This tracks the statements in [the manuscript](paper.tex), not the number of compiled modules. “Complete” means the named statement is proved with its original inputs. A result conditional on a ball cap, band estimate, or rank hypothesis does not establish that hypothesis for this model.

| Original result | Verified from the stated inputs? | Evidence and remaining gap |
|---|---|---|
| Theorem 1.1, projections | **Nonlinear measure, affine whole density, and positive volume/exact essential fibre supremum from the stated external inputs; actual sharpness families** | [Global measure](../../formal/ConditionalPowers/OriginalGrassmannMeasure.lean), [whole affine density](../../formal/ConditionalPowers/OriginalAffineGrassmann.lean), and [set passage](../../formal/ConditionalPowers/OriginalHausdorffProjection.lean) refer to the actual orthogonal projection in the original plane. Each [compact-image approximant](../../formal/ConditionalPowers/OriginalProjectedApproximant.lean) uses the proved measure statement. Section 2 dimension/entropy and the cited Section 7 compact-source approximation remain explicit. [Actual raw product](../../formal/ConditionalPowers/OriginalGrassmannProductLaw.lean) and [approximant](../../formal/ConditionalPowers/OriginalApproximantProductLaw.lean) now also discharge scalar analytic nullity from the genuine full-span positive similarity source. The [canonical similarity theorem](../../formal/ConditionalPowers/OriginalSimilarityLaw.lean) constructs its address map from the original maps and translations. [Borel Frostman extraction](../../formal/ConditionalPowers/OriginalBorelFrostman.lean) is now proved, rather than assumed, in the [nonlinear](../../formal/ConditionalPowers/OriginalGrassmannSourceLaw.lean), [affine](../../formal/ConditionalPowers/OriginalAffineSourceLaw.lean) and [per-approximant](../../formal/ConditionalPowers/OriginalApproximantSourceLaw.lean) statements. [Sharpness for every noninteger dimension](../../formal/ConditionalPowers/OriginalSharpIndices.lean) is unconditional, with the compact source, its actual probability and an explicit Schubert locus of exactly the stated codimension. [All real dimensions](../../formal/ConditionalPowers/OriginalSharpPaper.lean) further use only the Section 2 attained invariant rank formula on one concrete 169-map planar system for the integer branch; the strong separation, planar source dimension, rotations and length-zero direction are proved, not assumed. [Common return images](../../formal/ConditionalPowers/OriginalReturnApplications.lean) give both set conclusions, including the original generic rank in the remainder, with the same explicit Section 2/7 inputs; no carrier, power-dimension or per-member rank hypothesis. [Unconditional projection and pinned sharpness](../../formal/ConditionalPowers/OriginalDustSharp.lean) in every admissible dimension, including the integer endpoint: the same actual four-corner projected Bernoulli law has full local dimension and compact zero-length carrier; no generic projection theorem is assumed. The separate 169-map GP construction still has its own explicit input. |
| Theorem 1.2, graphs and pins | **Numbered measure and set conclusions for actual ordered mixed edges from explicit Section 2 inputs** | [Graph measure and set theorems](../../formal/ConditionalPowers/OriginalGeometricGraph.lean): real, separately chosen lengths and dot products; almost every pin gives AC and exact true posterior dimension nt-e. Compact class approximants plus their countable box covers give a nonempty full-dimensional set of distinct pins, positive edge-image volume and its Lebesgue-essential fibre-dimension supremum nt-e. [Actual independent raw star](../../formal/ConditionalPowers/OriginalPhysicalStarLaw.lean) derives the star law without a star density, generic rank or differential-motion assumption. [Actual length-star pieces](../../formal/ConditionalPowers/OriginalPhysicalLengthStar.lean) give L¹⁺ᵋ densities and a power L¹ translation modulus for whole original source cylinders of the **unsquared** nonlinear law. Each [raw edge norm](../../formal/ConditionalPowers/OriginalAnalyticNormInput.lean) can be supplied as a positive seminorm analytic away from zero. [One actual source for the whole graph](../../formal/ConditionalPowers/OriginalGraphSingleSource.lean) proves the measure conclusion directly for the unnormalized restriction: no per-star data or pin/source compatibility is assumed. [A heterogeneous original family](../../formal/ConditionalPowers/OriginalFamilyGraphSet.lean) gives the full-dimensional distinct-pin set from the cited Section 7 class approximants and box cover; their systems and affine changes of coordinates may all differ, and only the limiting dimension has to exceed k. Both use the same upstream linear projection data for each relevant arity, not a conditional-law hypothesis. The [direct product-source constructor](../../formal/ConditionalPowers/OriginalGraphProductSource.lean) proves scalar analytic nullity for both the centre and each grouped pin marginal. Production of the cited Section 2 dimension inputs and Section 7 approximants is separate. At the endpoint see [sharpness](../../formal/ConditionalPowers/OriginalSharpPaper.lean) for the precise single-system rank-formula input. [Common return images](../../formal/ConditionalPowers/OriginalReturnApplications.lean) give both set conclusions, including the original generic rank in the remainder, with the same explicit Section 2/7 inputs; no carrier, power-dimension or per-member rank hypothesis. [Unconditional projection and pinned sharpness](../../formal/ConditionalPowers/OriginalDustSharp.lean) in every admissible dimension, including the integer endpoint: the same actual four-corner projected Bernoulli law has full local dimension and compact zero-length carrier; no generic projection theorem is assumed. The separate 169-map GP construction still has its own explicit input. |
| Lemma 2.1, simultaneous source caps | **Complete from the cited product inputs** | [All-past, whole-child theorem](../../formal/ConditionalPowers/OriginalSimultaneousCaps.lean): for every positive ordinary past and every further duration, one deletion from the actual conditional law works for every map, radius factor, target, and arbitrary child continuation, including the child translation. Its only outside source results are frame invariance and the unconditional uniform linear-projection entropy bound on strict compact families, both cited in Section 2. These two inputs are explicit hypotheses; they are not themselves verified by this theorem. |
| Proposition 3.1, conditional convolution powers | **Complete from the cited product inputs** | [Full proposition](../../formal/ConditionalPowers/OriginalFullPower.lean) chooses the initial dimension tolerance before the compact family. It obtains a power-cost deletion of whole words and the original inverse-scale small-ball bound for the unrenormalized convolution in every cell and every transverse orthonormal chart. The [retained-event estimate](../../formal/ConditionalPowers/OriginalRetainedEvent.lean) builds the full multi-offset power directly from the true conditional prefix law and actual final hit event. |
| Lemma 3.2, few deficient nodes | **Complete from the cited product inputs** | [Original quantitative theorem](../../formal/ConditionalPowers/OriginalFewHistories.lean): after one uniform choice of time step the discarded mass is at most a fixed power of the terminal scale. The deleted set consists of whole actual terminal words and is determined by each path’s own cell, all unit transverse rows and the full doubly conditioned law before deletion. The proof constructs both source mark sets from the Section 2 inputs (unconditional compact-family projection entropy and frame invariance). |
| Lemma 4.1, Fourier operator | **Complete** | [Uniform operator theorem](../../formal/ConditionalPowers/TransverseOperator.lean): arbitrary amplitude, original finite source and bounded target, literal two ball bounds, exponent β=(α−η)/(2p), with the constant fixed before scale and finite alphabet. It assumes the caps, as does the manuscript lemma. |
| Proposition 4.2, physical gain | **Complete from the cited product inputs** | The [original physical gain](../../formal/ConditionalPowers/OriginalRawPhysicalBand.lean) yields a common open neighborhood of a compact set of strict surjections. It constructs the source prefix powers of Proposition 3.1 and the tails of Section 2 on the correct sequence of neighborhoods. A raw subprobability on bounded matrices can vary with the scale. Only the original parameter tube is assumed; its orthonormal coordinates and the ambient orthogonal projection have identical all-center ball bounds. The conclusion is for the full, uncut law. |
| Lemma 5.1, cylinder transfer | **Complete** | [Original transfer theorem](../../formal/ConditionalPowers/OriginalTransferFull.lean): from the manuscript's finite-list cylinder gains to density pieces and both actual conditional laws. The exact dimensions of the unrestricted and intermediate source measures enter as cited setup results, not conclusions from a new band estimate. |
| Lemma 6.1, parameter windows | **Complete** | [Original parameter-window theorem](../../formal/ConditionalPowers/OriginalParameterWindows.lean): an actual bounded-support Euclidean Frostman law is decomposed into the stated scales, using its true cell masses and an exceptional mass bound. |

**Dependency boundary.** The paper cites source results for the linear dimension formula, frame invariance, lower semicontinuity, and linear projection entropy. An attained rank-plus-cost minimum may help check a strict center, but a test for strictness alone does not supply finite-block entropy, deletion rates, or the simultaneous source caps.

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

The [projected-set statement](ProjectedSetStatement.lean) also permits a
positive-mass Borel subset of the set in each approximating model. The
[slicing argument](SetProjections.md) takes the essential supremum for
intrinsic volume restricted to the actual projection. It uses the same
exceptional set for the entire sequence of dimensions.

### Sharpness examples without a projection formula

[GPAllDirectionsStatement](GPAllDirectionsStatement.lean) supplies the scalar input for the integer branch of both sharpness examples by [prefix collision bounds](GaussianGridProjections.md). For these examples the [exact exceptional locus](SharpExceptions.md) is proved for the same source, with both null projected sets and mutually singular laws. The [endpoint](SharpEndpoints.md) works for every mixed edge list and every tuple of pins. This resolves the sharpness examples independently of the dimension formula used by the positive results.

### Hausdorff measure at the test exponent

[AnalyticFrostman](../../formal/ConditionalPowers/AnalyticFrostman.lean)
uses the positive dyadic net and compact extraction on an analytic
preimage. It needs no sigma-finiteness of Hausdorff measure.
[FrostmanConverse](../../formal/ConditionalPowers/FrostmanConverse.lean)
derives a measure inequality with the same constant for the diameter
normalization. It uses radii decreasing to the diameter, also at zero.
[FrostmanTests](../../formal/ConditionalPowers/FrostmanTests.lean)
gives both directions and the one-point test. See the
[Euclidean statements](AnalyticFrostmanStatement.lean).
This criterion requires an analytic exceptional set when applied at
an endpoint. A dimension bound alone does not establish nullity at
the critical exponent.

### Product models and two choices of measure on a slice

[ProductProjectionStatement](ProductProjectionStatement.lean) uses a model of dimension above each prescribed threshold. Its grid, span and analytic-nullity arguments apply to both projection maps. The existence of the approximating systems and the dimension inputs remain hypotheses.

For the rotating grid [GPExceptionalDirectionsStatement](GPExceptionalDirectionsStatement.lean) controls the exceptional angles for almost-everywhere conclusions under the projected law. The extension to length on the entire projected set in [GPLocalSlicesStatement](GPLocalSlicesStatement.lean) uses angular recurrence and proves a Lebesgue-null angular exception. [GPBranchCountStatement](GPBranchCountStatement.lean) includes the critical Hausdorff nullity and zero lower limit for each direction at Lebesgue-almost every value. Those conclusions alone say nothing at a value sampled from a singular projection.
