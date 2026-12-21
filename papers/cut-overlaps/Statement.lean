import CutOverlaps

/-!
# The rate argument for actual products and a stationary law

The process is two-sided and stationary, with the independent splice
absolutely continuous with respect to its law. Positive symbols
are used after restricting the alphabet. The maps are contractions
in the weak sense on a compact domain and extend to a neighbourhood
with a one-letter inverse bound and open images along the domain.
The real interval and planar constructors supply these data and
the canonical coding. The interval can touch its images. In the
plane the input is a compact core after any preliminary change
of coordinates and blocking.

The source supplies the endpoint truncation, prediction, common
test set and exterior-information estimates. The reference futures
are chosen by finitely many independent cuts and a conditioning
event of uniformly positive mass.

The first route tests the exact product partition. The second
route tests canonical components for every positive integer
exponent and then uses the remote refinements. Both start with
reports at ordinary exponential accuracy. These reports may
depend on the whole sample. The proof converts them into labels
of the spelling and merges spellings for the same map.

The general height-restricted comparison uses the following inputs.
On a connected compact inner domain in the complex plane,
the single-difference input is proved in full. The real-interval
constructor builds this complex neighborhood automatically.

* Interpolate.ordinary supplies ordinary exponential reports from
  the finite angular experiment in the strictly subcritical case.
  Deterministic localization at a finite list of prefixes follows
  from interpolation on the suffix image. The original real system
  inherits the reports by restricting a complex enlargement.
  Direct report inputs remain available for the general results.
* OffDiscs supplies a pointwise estimate for one difference at a time.
  The number of disks per unit height is independent of the radius.
* Projection entropy is the one-letter difference of conditional
  entropies given coded points. The Lyapunov exponent is the mean
  logarithmic contraction on the coded path. The normalized information
  of the observed grid converges in mean and almost surely.
  The output law is exact dimensional in the ambient space
  with the same exponent as the grid entropy. This is also the
  Hausdorff dimension of a Borel set of full mass and a lower
  bound for the dimension of every set of positive outer mass.
  This exponent equals
  the ratio of projection entropy to the Lyapunov exponent and
  never exceeds the ambient dimension.
  Only strictly below the ambient dimension do we require the additional
  inputs to identify the limit by the product rate.
* FiniteAngles (equivalently AngularInput) supplies conditional
  derivative entropy, a localized spelling label
  and a sample by a bounded number of independent cuts and screening.
  Only the diameters of images of a common coded point are needed.
  A compact connected carrier contains the invariant core inside
  the inner domain. Arithmetic of the two precisions, all geometric
  tests, the derivative rank and both success bounds follow from
  these inputs and the one-letter hypotheses.
* SectionLaw counts fillings by uniformly sampled length-ℓ words
  in a first-return list. The alternative target spellings are fixed.

The first grid refinement, the charging of rejected words, the
construction of the remote tree inequality and the limit for the
exact-product entropy rate are included below.
-/

/- Physical histories, the entropy price of delayed tests and
the deterministic loss at the two ends of each block. Only the
local costs specified in due remain to be estimated on average. -/
#check CutOverlaps.Dictionary.Frames.all_prices
#print CutOverlaps.Dictionary.Frames.Pace
#print CutOverlaps.Dictionary.Frames.due
#print CutOverlaps.Dictionary.Frames.allocation
#print CutOverlaps.Dictionary.Frames.interior
#check CutOverlaps.Dictionary.Frames.mean_bound
#check CutOverlaps.Dictionary.Frames.window
#check CutOverlaps.Dictionary.Frames.count_transfer
#check CutOverlaps.Dictionary.History.exchange
#check CutOverlaps.Dictionary.Packet.physical

/- Both sides of the packet argument evaluated with a single
independent copy, at every finite window length. -/
#check CutOverlaps.Dictionary.Packet.one_copy
#print CutOverlaps.Dictionary.Packet.oldRate
#print CutOverlaps.Dictionary.Packet.onePrice
#check CutOverlaps.Dictionary.Packet.diminishing
#check CutOverlaps.Dictionary.Packet.pile_budget
#check CutOverlaps.Dictionary.Packet.charged

/- Amplifying active groups of a product of old observations.
The given current projection error may depend on the current
coarse cell. It must cover all directions there. -/
#check CutOverlaps.Dictionary.Packet.long_gain
#check CutOverlaps.Dictionary.Packet.at_grid
#print CutOverlaps.Dictionary.Packet.current_gap
#print CutOverlaps.Dictionary.Packet.gap
#print CutOverlaps.Dictionary.Packet.credit
#print CutOverlaps.Dictionary.Packet.activeRate
#print CutOverlaps.Dictionary.Packet.incidence
#print CutOverlaps.Dictionary.Packet.hot
#check CutOverlaps.Dictionary.Packet.tags_trace
#print CutOverlaps.Dictionary.Packet.combined
#check CutOverlaps.Dictionary.Packet.successful
#check CutOverlaps.Dictionary.Packet.retain
#check CutOverlaps.Dictionary.Packet.current_price

/- Finite small-summand gain on the original Euclidean grid.
The statement holds for every unit vector of maximal eigenvalue
and every finitely supported independent reference law. -/
#check CutOverlaps.Dictionary.Packet.dyadic_gain
#check CutOverlaps.Dictionary.Packet.from_refinement
#print CutOverlaps.Dictionary.Packet.short
#print CutOverlaps.Dictionary.Packet.zeroMean
#print CutOverlaps.Dictionary.Packet.energy
#print CutOverlaps.Dictionary.Packet.Leading
#print CutOverlaps.Dictionary.Packet.project
#print CutOverlaps.Dictionary.Packet.H
#print CutOverlaps.Dictionary.Packet.noisy
#print CutOverlaps.Dictionary.Packet.loss
#check CutOverlaps.Dictionary.Packet.mass_bound
#check CutOverlaps.Dictionary.Packet.line_gain

/- The absolute count implies equality under exact
dimension of the actual coded law. Both word limits
and the lower inequality are independent of that count. -/
#check CutOverlaps.Dictionary.Similarity.equality
#print CutOverlaps.Dictionary.Natural.image
#print CutOverlaps.Dictionary.Natural.code
#print CutOverlaps.Ball.Exact
#check CutOverlaps.Dictionary.Natural.tube_sum
#check CutOverlaps.Dictionary.Natural.point_limit
#check CutOverlaps.Dictionary.Natural.mean_equation
#check CutOverlaps.Dictionary.Natural.lower_rate

/- Concrete affine systems with the actual stationary
word distributions. No posterior or sampling schedule
needs to be supplied. -/
#check CutOverlaps.Dictionary.Similarity.absolute
#print CutOverlaps.Dictionary.AbsoluteRare
#print CutOverlaps.Dictionary.absoluteCount
#print CutOverlaps.Dictionary.Natural.estimate
#print CutOverlaps.Dictionary.Natural.reading
#print CutOverlaps.Dictionary.RatioMark.maps
#print CutOverlaps.Dictionary.Layout.frames
#print CutOverlaps.Dictionary.Divide.layout
#check CutOverlaps.Dictionary.canonical
#check CutOverlaps.Dictionary.Layout.uniform
#check CutOverlaps.Dictionary.Layout.single_end
#check CutOverlaps.Dictionary.Accurate.bounds
#check CutOverlaps.Dictionary.AbsoluteRare.sparse

/- From a sparse absolute-variance survey to the true
word posterior on the original path space, and then to
the similarity rate inequality. -/
#check CutOverlaps.Dictionary.Similarity.from_sparse
#print CutOverlaps.Dictionary.Sparse
#print CutOverlaps.Dictionary.Survey
#print CutOverlaps.Dictionary.Series
#print CutOverlaps.Dictionary.Series.Bounds
#print CutOverlaps.Dictionary.Series.margin
#check CutOverlaps.Dictionary.Sparse.frequent
#check CutOverlaps.Dictionary.Kernel.pull_posterior
#check CutOverlaps.Dictionary.Series.choose
#check CutOverlaps.Dictionary.Series.query

/- Explicit finite sparse resolution on the true
posterior. The only small-set input to the estimates
is the actual absolute-variance count. -/
#check CutOverlaps.Dictionary.View.resolution
#check CutOverlaps.Dictionary.View.posterior
#print CutOverlaps.Dictionary.View
#print CutOverlaps.Dictionary.Frames.data
#print CutOverlaps.Dictionary.Frames.ready
#print CutOverlaps.Dictionary.Frames.reserve
#print CutOverlaps.Dictionary.Frames.budget
#print CutOverlaps.Dictionary.Frames.count
#print CutOverlaps.Dictionary.View.tail
#check CutOverlaps.Dictionary.View.transfer
#check CutOverlaps.Dictionary.View.retain
#check CutOverlaps.Dictionary.Shared.sparse_price

/- The actual finite product reference. A distinct
predictable decision is made for each shift, then the
expensive levels are united for the posterior. -/
#print CutOverlaps.Dictionary.Frames
#print CutOverlaps.Dictionary.Predict.marginals
#print CutOverlaps.Dictionary.Frames.expensive
#print CutOverlaps.Dictionary.Frames.rate
#print CutOverlaps.Dictionary.Frames.amount
#print CutOverlaps.Dictionary.Reference.variance
#print CutOverlaps.Dictionary.Predict.Rows
#check CutOverlaps.Dictionary.Frames.cheap_price
#check CutOverlaps.Dictionary.Frames.total_price
#check CutOverlaps.Dictionary.Frames.mean
#check CutOverlaps.Dictionary.Reference.energy
#check CutOverlaps.Dictionary.Reference.conditional
#check CutOverlaps.Dictionary.Predict.Rows.transfer

/- Pointwise transfer of arbitrary reference motion to
the true relative posterior. The mask is enlarged over
a one-sided remote interval and a fixed local width. -/
#print CutOverlaps.Dictionary.Transfer.Readers
#print CutOverlaps.Dictionary.Transfer.Board
#print CutOverlaps.Dictionary.Transfer.total
#print CutOverlaps.Dictionary.Transfer.Board.point
#print CutOverlaps.Dictionary.Transfer.Board.bill
#check CutOverlaps.Dictionary.Transfer.Board.posterior
#check CutOverlaps.Dictionary.Transfer.size
#check CutOverlaps.Dictionary.Transfer.Readers.pair

/- The ordinary Euclidean grids and the vector loss
estimate are now unconditional. The sparse-resolution
implication is the remaining input to this endpoint. -/
#check CutOverlaps.Dictionary.Similarity.euclidean
#check CutOverlaps.Dictionary.Odds.adding
#check CutOverlaps.Dictionary.Odds.integrated_threshold
#check CutOverlaps.Dictionary.Odds.scalar
#print CutOverlaps.Dictionary.Odds.testCost
#print CutOverlaps.Dictionary.Narrow.spread
#print CutOverlaps.Dictionary.Affine.Frequent

/- Ordinary vector entropy loss via one scalar
threshold estimate and adaptive binary cuts. -/
#check CutOverlaps.Dictionary.Similarity.threshold
#print CutOverlaps.Dictionary.Narrow.Scalar
#print CutOverlaps.Dictionary.Narrow.apart
#print CutOverlaps.Dictionary.Narrow.uniform
#check CutOverlaps.Dictionary.Narrow.adding
#check CutOverlaps.Dictionary.Narrow.local_tests
#check CutOverlaps.Dictionary.Narrow.allocate
#check CutOverlaps.Dictionary.Narrow.root_cost
#check CutOverlaps.Dictionary.Narrow.table_entropy

/- Adaptive binary cuts, with arbitrary event costs
that add across the children at most to the parent. -/
#check CutOverlaps.Dictionary.Narrow.adaptive
#print CutOverlaps.Dictionary.Narrow.Cuts
#print CutOverlaps.Dictionary.Narrow.Stable
#print CutOverlaps.Dictionary.Narrow.Bill
#check CutOverlaps.Dictionary.Narrow.Bill.root
#check CutOverlaps.Dictionary.Narrow.halve
#check CutOverlaps.Dictionary.Narrow.distinguishes

/- The dispersion budget for the ordinary translated
grids is obtained from the pointwise cell information.
The entropy loss for independent sums remains explicit. -/
#check CutOverlaps.Dictionary.Similarity.ordinary
#print CutOverlaps.Dictionary.Dyadic.Loss
#print CutOverlaps.Dictionary.Dyadic
#check CutOverlaps.Dictionary.Dyadic.pointwise
#check CutOverlaps.Dictionary.Dyadic.budget
#check CutOverlaps.Dictionary.Dyadic.Chart.label
#check CutOverlaps.Dictionary.Dyadic.height
#check CutOverlaps.Dictionary.Dyadic.entropy

/- The rate at which sparse observations can retain
translation entropy is bounded by the entropy rate
of the linear factors. The end application uses the
sparse-resolution implication explicitly. -/
#check CutOverlaps.Dictionary.Affine.normalized
#check CutOverlaps.Dictionary.Affine.upper
#print CutOverlaps.Dictionary.Affine.Frequent
#check CutOverlaps.Dictionary.Affine.endpoint
#check CutOverlaps.Dictionary.Similarity.rate_eq
#check CutOverlaps.Dictionary.Similarity.charged
#check CutOverlaps.Dictionary.Similarity.from_resolution
#print CutOverlaps.Dictionary.Similarity.parts
#print CutOverlaps.Dictionary.Similarity.exponent

/- Accounting for the ordered linear factors on the
actual posterior law. Only the translated mask is
required to be observed. -/
#check CutOverlaps.Dictionary.Affine.posterior_bound
#print CutOverlaps.Dictionary.Affine.Query
#print CutOverlaps.Dictionary.Posterior
#print CutOverlaps.Dictionary.Affine.Query.draw
#print CutOverlaps.Dictionary.Affine.Query.reward
#print CutOverlaps.Dictionary.Affine.Query.lost
#check CutOverlaps.Dictionary.Posterior.test
#check CutOverlaps.Dictionary.Affine.record_cost
#check CutOverlaps.Dictionary.Affine.prior
#check CutOverlaps.Dictionary.Affine.Query.total

/- Returning to the original law before adding the ordered
linear factors. The grid comparison uses the actual average
distance of two conditionally independent draws. The masks
are fixed while refining the law. -/
#check CutOverlaps.Dictionary.mixtures
#print CutOverlaps.Dictionary.Grids
#print CutOverlaps.Dictionary.Panel
#print CutOverlaps.Dictionary.Supported
#print CutOverlaps.Dictionary.Cell.scatter
#print CutOverlaps.Dictionary.Cell.moment
#print CutOverlaps.Dictionary.Cell.average
#print CutOverlaps.Dictionary.Split.child
#check CutOverlaps.Dictionary.Panel.priced
#check CutOverlaps.Dictionary.Panel.labeled
#check CutOverlaps.Dictionary.Grids.tail
#check CutOverlaps.Dictionary.Cell.refined
#check CutOverlaps.Dictionary.Split.reveal
#check CutOverlaps.Dictionary.Split.code

/- A single deterministic profile controls every admissible
law on the subset sums of a list, for every choice of levels.
The two inputs from dispersion theory are in Gauge. The last
entry applies the delay theorem to actual affine products. -/
#check CutOverlaps.Dictionary.universal
#print CutOverlaps.Dictionary.Gauge
#print CutOverlaps.Dictionary.Law
#print CutOverlaps.Dictionary.Fits
#print CutOverlaps.Dictionary.collisions
#print CutOverlaps.Dictionary.sumEntropy
#print CutOverlaps.Dictionary.Mask
#check CutOverlaps.Dictionary.Scale.hard
#check CutOverlaps.Dictionary.Scale.cover
#check CutOverlaps.Dictionary.independent
#check CutOverlaps.Dictionary.rare
#print CutOverlaps.Dictionary.Test
#print CutOverlaps.Dictionary.Test.reward
#print CutOverlaps.Dictionary.Test.lost
#check CutOverlaps.Dictionary.Affine.sparse_entropy
#print CutOverlaps.Dictionary.Affine.Observation
#print CutOverlaps.Dictionary.Affine.Supported
#print CutOverlaps.Dictionary.Affine.factors
#print CutOverlaps.Dictionary.Affine.vectors
#check CutOverlaps.Dictionary.Affine.representation

/- Delayed observations for similarity systems. The finite
quantitative inequality permits pairwise sparse starts, arbitrary
measurable exceptional levels and profiles of infinite support.
The asymptotic result uses the independent offsets of the paper. -/
#check CutOverlaps.Lags.delay
#check CutOverlaps.Lags.quantitative
#print CutOverlaps.Lags.Batch
#print CutOverlaps.Lags.Batch.mean
#print CutOverlaps.Lags.Batch.reward
#print CutOverlaps.Lags.Experiment
#print CutOverlaps.Lags.Draws.plan
#print CutOverlaps.Lags.Draws.start
#print CutOverlaps.Lags.Profile
#print CutOverlaps.Lags.Pace
#print CutOverlaps.Lags.Schedule
#print CutOverlaps.Lags.Schedule.score
#print CutOverlaps.Lags.Profile.row
#check CutOverlaps.Lags.sparse
#check CutOverlaps.Lags.estimate
#check CutOverlaps.Lags.all_starts
#check CutOverlaps.Lags.Profile.remote
#check CutOverlaps.Lags.Profile.simultaneous
#check CutOverlaps.Lags.score_bound

/- Algebraic generators in complex and real coordinates.
Specified only on the original core or real interval,
one nonzero polynomial relation per generator suffices.
All degrees, continuation domains and numerical constants
are internal to the proof. -/
#check CutOverlaps.Components.Realized.real_unit_algebraic
#check CutOverlaps.Components.Realized.real_algebraic
#check CutOverlaps.Components.Realized.plane_algebraic
#check CutOverlaps.Components.Realized.axis_algebraic
#print CutOverlaps.Elimination.RealLetters
#print CutOverlaps.Elimination.Letters
#print CutOverlaps.Elimination.Graph
#print CutOverlaps.Elimination.box
#print CutOverlaps.Elimination.exponents
#check CutOverlaps.Elimination.Letters.equality
#check CutOverlaps.Elimination.Letters.differences
#check CutOverlaps.Elimination.Graph.difference
#check CutOverlaps.Elimination.Graph.compose
#check CutOverlaps.Elimination.project
#check CutOverlaps.Elimination.kernel
#check CutOverlaps.Barrier.Differences.equality
#print CutOverlaps.Barrier.Differences
#print CutOverlaps.Barrier.Equation
#check CutOverlaps.Barrier.Equation.grow
#check CutOverlaps.Barrier.loss_power

/- Rational generators or exponential logarithmic growth.
No first-return bound is used here. The only geometric
experiment still required in strict deficit is FiniteAngles. -/
#check CutOverlaps.Components.Realized.real_unit_rational
#check CutOverlaps.Components.Realized.real_rational
#check CutOverlaps.Components.Realized.plane_rational
#check CutOverlaps.Components.Realized.axis_rational
#print CutOverlaps.Growth.Quotients
#print CutOverlaps.Growth.RealQuotients
#print CutOverlaps.Growth.Germs
#check CutOverlaps.Lift.Enclosure.rational_equality
#check CutOverlaps.Growth.Germs.equality
#check CutOverlaps.Growth.Quotients.equality
#check CutOverlaps.Geometric.HeightGrowth.equality
#print CutOverlaps.Geometric.HeightGrowth
#print CutOverlaps.Geometric.AllPairs
#check CutOverlaps.Growth.height_growth
#check CutOverlaps.Growth.comparison
#print CutOverlaps.Growth.Fraction
#check CutOverlaps.Growth.polynomial

/- Actual analytic systems. These entries use the finite derivative
experiment and, for the rate equality, a conditional first-return
bound. The ordinary exponential reports are proved internally. -/
#check CutOverlaps.Components.Realized.real_unit_angular
#check CutOverlaps.Components.Realized.real_angular
#check CutOverlaps.Components.Realized.plane_angular
#check CutOverlaps.Components.Realized.axis_angular
#check CutOverlaps.Components.Realized.after_angles
#check CutOverlaps.Components.Realized.after_real_angles
#print CutOverlaps.Components.Realized.Closing
#print CutOverlaps.Geometric.FiniteAngles
#check CutOverlaps.Interpolate.ordinary
#check CutOverlaps.Lift.Enclosure.ordinary
#check CutOverlaps.Components.RegularSystem.strict_derivative
#check CutOverlaps.Interpolate.witnesses
#check CutOverlaps.Interpolate.locate
#check CutOverlaps.Interpolate.uniform
#print CutOverlaps.Interpolate.Frame
#print CutOverlaps.Interpolate.Control
#print CutOverlaps.Interpolate.Tube

/- From finite angular sampling and deterministic common-suffix
estimates to ordinary precision. The laws at the sites, their
probability comparisons and the choice of scale are internal. -/
#check CutOverlaps.Components.Realized.witness_real
#check CutOverlaps.Components.Realized.witness_complex
#check CutOverlaps.Guarded.compressed
#print CutOverlaps.Guarded.Witnesses
#print CutOverlaps.Guarded.Witness
#print CutOverlaps.Guarded.offset
#print CutOverlaps.Amplitude.Estimates
#check CutOverlaps.Guarded.from_angles
#check CutOverlaps.Guarded.calendar
#check CutOverlaps.Guarded.listed
#check CutOverlaps.Guarded.at_witness
#check CutOverlaps.Guarded.band
#check CutOverlaps.Guarded.uniform_site
#check CutOverlaps.Angles.Draw.site_same
#check CutOverlaps.Angles.Draw.true_site
#check CutOverlaps.Angles.Draw.false_site
#check CutOverlaps.Guarded.plan_ordinary
#print CutOverlaps.Guarded.Plans
#print CutOverlaps.Guarded.Listed
#check CutOverlaps.Guarded.cheap

/- A low-cost initial label with two anchors and a common suffix.
The short-future comparison permits a further bit with no locality
requirement. It holds for any atom size in the point reading. -/
#check CutOverlaps.Components.Realized.sites_real
#check CutOverlaps.Components.Realized.sites_complex
#check CutOverlaps.Anchor.ordinary
#print CutOverlaps.Anchor.Sites
#print CutOverlaps.Anchor.Terminal
#check CutOverlaps.Anchor.start
#check CutOverlaps.Anchor.chord
#check CutOverlaps.Anchor.pair
#check CutOverlaps.Phase.Presentation.visible_price
#print CutOverlaps.Phase.Presentation.visible
#check CutOverlaps.Signal.reading
#check CutOverlaps.Phase.Presentation.forward_price
#check CutOverlaps.Phase.Presentation.inverse_price

/- Compression of a spelling by boundedly many sites.
The information assumption concerns the original source.
A single set of observations, independent given the spelling,
serves all the bands and all the proposals at that length. -/
#check CutOverlaps.Components.Realized.signal_real
#check CutOverlaps.Components.Realized.signal_rate
#check CutOverlaps.Signal.Source.ordinary
#print CutOverlaps.Signal.Source
#print CutOverlaps.Signal.Copies
#print CutOverlaps.Signal.Copies.Stages
#print CutOverlaps.Signal.Copies.Checks
#check CutOverlaps.Signal.transfer
#check CutOverlaps.Signal.Copies.report
#check CutOverlaps.Signal.Copies.information
#check CutOverlaps.Signal.band_mass
#check CutOverlaps.Signal.step
#check CutOverlaps.Signal.iterate

/- Positivity without comparison hypotheses. The metric result
does not require rates of contraction or separation of maps.
The analytic constructors give actual Hausdorff dimensions. -/
#check CutOverlaps.Components.Shrinking.classification
#check CutOverlaps.Components.Realized.unit_intrinsic
#check CutOverlaps.Components.Realized.real_intrinsic
#check CutOverlaps.Components.Realized.plane_intrinsic
#print CutOverlaps.Components.Realized.Intrinsic
#check CutOverlaps.Components.Realized.entropy_iff
#check CutOverlaps.Components.Realized.diffuse_iff
#check CutOverlaps.Phase.Presentation.uniform_increase
#check CutOverlaps.Phase.Presentation.no_atoms_iff
#check CutOverlaps.PairReader.uniform_cost
#check CutOverlaps.PairReader.increase
#check CutOverlaps.PairReader.undo

/- Entirely real interval data. The original interval suffices for
ordinary reports and the derivative experiment. The deterministic
comparison uses an arbitrarily small real enlargement and is
required only in the presence of exponential clusters of distinct
maps at every double-exponential accuracy. -/
#check CutOverlaps.Components.Realized.real_unit_dimension
#check CutOverlaps.Components.Realized.real_dimension
#check CutOverlaps.Components.Realized.enclosed_dimension
#print CutOverlaps.Components.Realized.RealInputs
#print CutOverlaps.Lift.IntervalReports
#print CutOverlaps.Lift.IntervalAccurate
#print CutOverlaps.Lift.Enclosure
#print CutOverlaps.Components.Realized.Closing
#print CutOverlaps.Products.Crowding
#print CutOverlaps.Products.Cloud
#check CutOverlaps.Products.at_rate
#check CutOverlaps.Components.ExpReports.precision
#check CutOverlaps.Lift.Enclosure.comparison
#check CutOverlaps.Lift.Comparison.from_tests
#check CutOverlaps.Lift.Comparison.remote
#check CutOverlaps.Components.Realized.holomorphic_tests
#check CutOverlaps.Lift.Aligned.ordinary
#check CutOverlaps.Lift.Aligned.lift_accuracy
#check CutOverlaps.Segment.propagate
#check CutOverlaps.Segment.real_peak
#check CutOverlaps.Segment.sample

/- Intermediate complexified interval data. Every finite modulus
experiment uses the original real maps. The ordinary reports
and first-return count are stated on one complex enlargement.
The comparison is needed only strictly below dimension one. -/
#check CutOverlaps.Components.Realized.unit_interval_dimension
#check CutOverlaps.Components.Realized.interval_dimension
#print CutOverlaps.Components.Realized.IntervalFormula
#print CutOverlaps.Lift.Inputs
#print CutOverlaps.Lift.Aligned
#check CutOverlaps.Lift.Aligned.angles
#check CutOverlaps.Lift.Aligned.entropy
#check CutOverlaps.Lift.Aligned.lyapunov
#check CutOverlaps.Lift.Aligned.point
#check CutOverlaps.Lift.Aligned.labels
#check CutOverlaps.Lift.Aligned.derivative
#check CutOverlaps.Lift.tube
#check CutOverlaps.Lift.trace
#check CutOverlaps.Lift.lift
#check CutOverlaps.Lift.radius

/- Complex analytic domains. The real axis is allowed, with a
complex neighborhood and one-coordinate derivative reading.
The Subcritical predicate has exactly three comparison inputs.
The constants and the centers in the zero estimate are uniform
over all height cutoffs and sufficiently small exclusion radii. -/
#check CutOverlaps.Components.Realized.plane_dimension
#check CutOverlaps.Components.Realized.axis_dimension
#print CutOverlaps.Components.Realized.Subcritical
#print CutOverlaps.Components.Realized.Formula
#check CutOverlaps.Components.Realized.holomorphic_dimension
#check CutOverlaps.Zeros.off_discs
#check CutOverlaps.Zeros.analytic_centers
#check CutOverlaps.Zeros.Layout.discs
#print CutOverlaps.Zeros.PointBounds
#check CutOverlaps.Zeros.uniform_chain
#check CutOverlaps.Zeros.carry
#check CutOverlaps.Zeros.local_zeros
#print CutOverlaps.Zeros.Protected
#check CutOverlaps.Zeros.zero_free
#check CutOverlaps.Zeros.peel

/- The angular precursor takes place on words only. One experiment
at the origin works at every offset. Its information gain still has
to be supplied. The common continuation and first-stop bounds are
proved below directly from the process and derivative assumptions. -/
#check CutOverlaps.Components.Realized.finite_dimension
#print CutOverlaps.Geometric.FiniteAngles
#check CutOverlaps.Geometric.WordExperiment.mk
#print CutOverlaps.Geometric.Together
#print CutOverlaps.Angles.onWords
#print CutOverlaps.Angles.pieces
#print CutOverlaps.Angles.stitch
#check CutOverlaps.Geometric.angular_iff_words
#check CutOverlaps.Geometric.angular_iff_origin
#check CutOverlaps.Angles.retained_small
#check CutOverlaps.Continuations.derivative_stops
#check CutOverlaps.Continuations.at_stop
#print CutOverlaps.Continuations.failures
#print CutOverlaps.Continuations.stop
#print CutOverlaps.Continuations.scale
#print MobiusOverlaps.Cuts.Process.good
#check CutOverlaps.Continuations.simultaneous
#print CutOverlaps.Continuations.Comparison
#print CutOverlaps.Continuations.Sparse
#check CutOverlaps.Continuations.all_prefixes
#check CutOverlaps.Continuations.every_stop

/- The two measure dimensions are defined using Mathlib's dimH.
No additional comparison input is needed for the version with
the projection entropy. -/
#check CutOverlaps.Components.Realized.hausdorff_dimension
#check CutOverlaps.Phase.Presentation.image_hausdorff
#print CutOverlaps.Ball.Hausdorff
#print CutOverlaps.Ball.lowerDimension
#print CutOverlaps.Ball.upperDimension
#check CutOverlaps.Ball.hausdorff
#check CutOverlaps.Ball.absolute
#check CutOverlaps.Ball.dimension_upper

/- Pointwise information and actual open balls. Exact dimensionality
with exponent equal to projection entropy divided by the Lyapunov
exponent needs none of the four additional comparison inputs. -/
#check CutOverlaps.Components.Realized.exact_dimension
#print CutOverlaps.Ball.Exact
#print CutOverlaps.Phase.Presentation.imageLaw
#check CutOverlaps.Phase.Presentation.exact_point
#check CutOverlaps.Phase.Presentation.almost_grid
#check CutOverlaps.Phase.Presentation.hidden_information
#check CutOverlaps.Information.observed_lower
#check CutOverlaps.Information.spelling
#print CutOverlaps.Information.hiddenRate
#print CutOverlaps.Information.sourceRate
#print CutOverlaps.Information.Readable
#print CutOverlaps.Cells.Quote
#print CutOverlaps.Moment

/- The ambient cap and the two convergence statements hold for
the actual coding. Identifying the cap with the minimum involving
the exact product rate needs extra inputs only below full dimension. -/
#check CutOverlaps.Components.Realized.capped_information
#check CutOverlaps.Phase.Presentation.information_limit
#check CutOverlaps.Phase.Presentation.event_estimate
#check CutOverlaps.Phase.Presentation.grid_limit
#check CutOverlaps.Phase.Presentation.ratio_cap
#check CutOverlaps.Phase.Presentation.decode_reading
#print CutOverlaps.Phase.Presentation.surprise
#print CutOverlaps.Chunk.potential
#print CutOverlaps.Chunk.reward

/- The projection-entropy lower bound is unconditional.
The equality uses ordinary reports at the projection entropy rate,
the angular experiment, the pointwise disk input and SectionLaw. -/
#check CutOverlaps.Components.Realized.equality
#check CutOverlaps.Components.Realized.projected
#print CutOverlaps.Phase.Presentation.projectionEntropy
#print CutOverlaps.Phase.Presentation.lyapunov
#print CutOverlaps.Phase.Presentation.ratio
#print CutOverlaps.Observation.projection
#print CutOverlaps.Observation.cost
#check CutOverlaps.Phase.Presentation.entropy_profile
#check CutOverlaps.Phase.Presentation.simultaneous_prefixes
#check CutOverlaps.Phase.Presentation.telescope
#check CutOverlaps.Phase.Presentation.projection_rate

/- From sampled angular entropy and labels to actual grid tests.
The top-level conclusion has no additional geometric test input. -/
#check CutOverlaps.Components.Realized.angular
#print CutOverlaps.Geometric.AngularInput
#check CutOverlaps.Geometric.AngularDraw.mk
#print CutOverlaps.TestGeometry.Tight
#check CutOverlaps.TestGeometry.chart
#check CutOverlaps.TestGeometry.Window.mk
#check CutOverlaps.TestGeometry.Constants.mk
#print CutOverlaps.TestGeometry.anchor
#print CutOverlaps.TestGeometry.target
#check CutOverlaps.Amplitude.Controlled.mk
#check CutOverlaps.Amplitude.Estimates.mk
#check CutOverlaps.Amplitude.Test.mk

/- Uniform distortion of actual derivatives and secants, and a
canonical rank at a prescribed base point. -/
#check CutOverlaps.Components.Realized.dyadic
#check CutOverlaps.Geometric.DyadicLaw.mk
#check CutOverlaps.Geometric.DyadicSample.mk
#check CutOverlaps.Geometric.DyadicDraw.mk
#check CutOverlaps.Geometric.DyadicChart.mk
#check CutOverlaps.Distortion.analytic
#check CutOverlaps.Distortion.Data.mk
#check CutOverlaps.Distortion.Step.mk
#check CutOverlaps.Distortion.Data.all_words
#check CutOverlaps.Distortion.Data.quadratic
#check CutOverlaps.Distortion.Data.bilipschitz
#check CutOverlaps.Distortion.Data.annulus
#check CutOverlaps.Distortion.Data.bands
#print CutOverlaps.Distortion.Standard
#print CutOverlaps.Distortion.Data.rate
#print CutOverlaps.Distortion.Relative
#print CutOverlaps.Distortion.rank
#print CutOverlaps.Distortion.index

/- Derivatives of actual compositions, chart boundaries, and the
linearized geometric estimates remaining at each scale. -/
#check CutOverlaps.Components.Realized.taylor
#check CutOverlaps.Geometric.TaylorLaw.mk
#check CutOverlaps.Geometric.TaylorSample.mk
#check CutOverlaps.Geometric.TaylorChart.mk
#check CutOverlaps.Angles.SlopeExperiment.mk
#check CutOverlaps.Angles.Annulus.mk
#check CutOverlaps.Angles.Annulus.line
#check CutOverlaps.Angles.Annulus.plane
#check CutOverlaps.Angles.Bands.mk
#check CutOverlaps.Angles.Taylor.mk
#print CutOverlaps.Angles.fits
#print CutOverlaps.Angles.modulus
#print CutOverlaps.Angles.polar
#print CutOverlaps.Angles.radial
#print CutOverlaps.Angles.slope
#print CutOverlaps.Angles.scaled
#print CutOverlaps.Angles.Readout.vector
#print CutOverlaps.Angles.Readout.cells
#print CutOverlaps.Angles.grid
#check CutOverlaps.Angles.slope_diameter
#check CutOverlaps.Angles.Taylor.packing

/- Derivative entropy and geometric packing for one fine cell.
All exponents precede the choice of individual samples. -/
#check CutOverlaps.Components.Realized.packed
#print CutOverlaps.Angles.UniformProfile
#check CutOverlaps.Angles.Exponents.mk
#check CutOverlaps.Geometric.PackedLaw.mk
#check CutOverlaps.Geometric.PackedSample.mk
#check CutOverlaps.Geometric.PackedChart.mk
#check CutOverlaps.Angles.DerivativeDraw.mk
#check CutOverlaps.Angles.Packing.mk
#print CutOverlaps.Angles.boxes
#check CutOverlaps.Angles.heavy_near
#check CutOverlaps.Angles.Packing.lists
#check CutOverlaps.Angles.Exponents.budgets

/- The common entropy flag, the actual product integral and
the remaining deterministic compatibility lists. -/
#check CutOverlaps.Components.Realized.angles
#check CutOverlaps.Geometric.AngleLaw.mk
#check CutOverlaps.Geometric.AngleSample.mk
#check CutOverlaps.Geometric.AngleChart.mk
#check CutOverlaps.Angles.Draw.mk
#check CutOverlaps.Angles.Screen.mk
#check CutOverlaps.Angles.Children.mk
#print CutOverlaps.Angles.Screening
#print CutOverlaps.Angles.angleLaw
#print CutOverlaps.Angles.heavy
#print CutOverlaps.Angles.frame
#print CutOverlaps.Angles.matchSet
#print CutOverlaps.Angles.Draw.flag
#print CutOverlaps.Angles.Draw.accept
#print CutOverlaps.Angles.Draw.ListedCells
#check CutOverlaps.Angles.proposal_law
#check CutOverlaps.Angles.Draw.true_success
#check CutOverlaps.Angles.Draw.false_success

/- The single-difference input and the resulting rate statement.
Z may be the original invariant set. The lengths and loss constants
are chosen before the probe laws are requested. -/
#check CutOverlaps.Components.Realized.localized
#print CutOverlaps.Geometric.OffDiscs
#print CutOverlaps.Geometric.DiscEstimates
#print CutOverlaps.Geometric.PointEstimate
#print CutOverlaps.Geometric.Relevant
#print CutOverlaps.Geometric.pairHeight
#print CutOverlaps.Geometric.normGap
#print CutOverlaps.Geometric.contrast
#print CutOverlaps.Geometric.Localized
#print CutOverlaps.Geometric.Localization
#check CutOverlaps.Geometric.OffDiscs.uniform
#check CutOverlaps.Geometric.ProbeLaw.mk
#check CutOverlaps.Geometric.ProbeSample.mk
#check CutOverlaps.Geometric.Probes.mk

/- Arbitrary residual single-word avoidance and its use in both experiments.
The alphabet, residual and exponential base are fixed before the
word length, the centers and the final continuation length. -/
#print CutOverlaps.Avoid.Moving
#print CutOverlaps.Avoid.Lower
#print CutOverlaps.Avoid.Separated
#print CutOverlaps.Avoid.exponent
#print CutOverlaps.Avoid.Scale
#print CutOverlaps.Avoid.safe
#print CutOverlaps.Avoid.FirstCut
#print CutOverlaps.Grid.later
#check CutOverlaps.Components.RegularSystem.outer_scale
#check CutOverlaps.Components.RegularSystem.safe_iff
#check CutOverlaps.Geometric.Sample.of_discs

/- The rate statement. -/
#check CutOverlaps.Components.Realized.geometric
#check CutOverlaps.rate_from_products
#print CutOverlaps.Geometric.Families
#check CutOverlaps.Geometric.Law.mk
#check CutOverlaps.Geometric.Sample.mk
#check CutOverlaps.Geometric.ProductTests.mk
#print CutOverlaps.Geometric.height
#print CutOverlaps.Geometric.permitted
#check CutOverlaps.Geometric.ProductTests.of_height
#print CutOverlaps.Geometric.width
#print CutOverlaps.Geometric.rare
#print CutOverlaps.Geometric.gap

/- The interval and planar constructors. -/
#check CutOverlaps.Components.Realized.unit_interval
#check CutOverlaps.Components.Realized.plane
#check CutOverlaps.Components.Realized.axis
#check CutOverlaps.Components.Realized.mk
#print CutOverlaps.Components.originalLabel
#check CutOverlaps.Components.Realized.rate
#check CutOverlaps.Components.Realized.comparison
#check CutOverlaps.rate_from_ordinary
#print CutOverlaps.Components.OrdinaryReports
#print CutOverlaps.First.Tests
#print CutOverlaps.First.Reports
#check CutOverlaps.First.Trial.mk
#print CutOverlaps.First.AllTargets
#check CutOverlaps.First.AllTargets.real
#check CutOverlaps.First.Tests.exact_rate

/- A single translation is constructed for the path law before
the endpoint data are chosen. The extension and the one-letter
coding identity give every grid estimate. The original tests now
live on paths and only the coordinates and one flag are read. -/
#check CutOverlaps.rate_at_one_phase
#check CutOverlaps.rate_from_charts
#check CutOverlaps.Phase.Presentation.mk
#check CutOverlaps.Phase.Coding.mk
#print CutOverlaps.Phase.Coding.Good
#print CutOverlaps.Phase.Reports
#print CutOverlaps.Phase.AtScale
#check CutOverlaps.Phase.Trial.mk
#check CutOverlaps.Grid.Chart.mk

/- For a fixed nested family of finite readings the entropy
profile is a decreasing infimum constructed from the stationary
process. Lists and geometric errors suffice in every grid step. -/
#check CutOverlaps.rate_from_static_grids
#print CutOverlaps.Grid.StationaryReports
#print CutOverlaps.Grid.StationaryAt
#check CutOverlaps.Grid.StationaryTrial.mk
#check CutOverlaps.Grid.Recovery.mk
#print CutOverlaps.Cells.Lists
#check CutOverlaps.Grid.Scales.mk
#print CutOverlaps.Grid.Scales.profile

/- A single coordinate chart for a report and a continuation
provides dyadic tests for proposed spellings. Component cuts and
the union of the selected tests are constructed in Lean. -/
#check CutOverlaps.rate_from_points
#print CutOverlaps.Grid.PointReports
#print CutOverlaps.Grid.PointsAt
#check CutOverlaps.Grid.Plot.mk
#print CutOverlaps.Grid.Pieces
#check CutOverlaps.Grid.Layout.mk
#check CutOverlaps.Decision.Probe.mk

/- It suffices to give a single proposed cut and a binary test
for any unresolved set of word atoms inside a report and a short
continuation. Tests are checked on the unrestricted experiment.
The tree, decoding and full charge are then automatic. -/
#check CutOverlaps.rate_from_proposals
#print CutOverlaps.Grid.ProposalReports
#print CutOverlaps.Grid.ProposalAt
#check CutOverlaps.Grid.OfferTrial.mk
#check CutOverlaps.Grid.Scheme.mk
#print CutOverlaps.Grid.Offers
#check CutOverlaps.Grid.Proposal.mk

/- The reference law consists of an independent past, stationary
word and selected future. The endpoint event and a good short
continuation give the comparison sample before an independent
translate is added. The remaining leaf, profile and geometric
inputs are listed in Witness. -/
#check CutOverlaps.rate_from_samples
#print CutOverlaps.Grid.SampleReports
#print CutOverlaps.Grid.SampleAt
#check CutOverlaps.Grid.Trial.mk
#check CutOverlaps.Grid.Selection.mk
#check CutOverlaps.Grid.Witness.mk
#check CutOverlaps.Grid.Directions.mk

/- With finite witness experiments the remote-scale estimate
follows from the tests, measures and grid readings below. -/
#check CutOverlaps.rate_from_tests
#print CutOverlaps.Grid.TestReports
#print CutOverlaps.Grid.TestsAt
#check CutOverlaps.Grid.Certificate.mk
#check CutOverlaps.Grid.Analysis.mk
#check CutOverlaps.Grid.Trace.mk

/- The stronger sampling theorem allows a challenge to read
the full exterior of the tested interval. -/
#check CutOverlaps.Slots.outside_blocks
#print CutOverlaps.OutsideTests
#print CutOverlaps.Challenge

/- The interface using the remote-scale estimate directly. -/
#check CutOverlaps.rate_transfer
#check MobiusOverlaps.Cuts.Process.mk
#print MobiusOverlaps.Cuts.Process.Positive
#check CutOverlaps.Components.Action.mk
#check CutOverlaps.Components.Extension.mk
#print CutOverlaps.selected
#print CutOverlaps.Components.ExpReports
#print CutOverlaps.Components.Accurate
#print CutOverlaps.Components.Apart
#print CutOverlaps.Components.TreeReports
#print CutOverlaps.Components.TreeAt
#print CutOverlaps.Components.Profile.price
#print CutOverlaps.Ends.rejected
#print CutOverlaps.Components.SectionLaw
#print CutOverlaps.Components.CountsAt
#print CutOverlaps.Slots.fillings
#print CutOverlaps.Slots.Fixed
#print CutOverlaps.Components.successful
#print CutOverlaps.Components.returns
#print CutOverlaps.Components.Branch
#print CutOverlaps.rateOf

/- Finite measures and a common truncation. -/
#check CutOverlaps.choose_high
#check CutOverlaps.localized
#check CutOverlaps.high_lower
#check CutOverlaps.FamilyAC.ac
#check CutOverlaps.FamilyAC.bound
#check CutOverlaps.integrate_sections

/- Maximal control of the word cylinders. -/
#check CutOverlaps.Reading.weak
#check CutOverlaps.choose_end
#check CutOverlaps.left_only
#check CutOverlaps.right_only

/- The actual law with a resampled past and future. -/
#check CutOverlaps.right_base
#check CutOverlaps.experiment_mass
#check CutOverlaps.experiment_ac
#check CutOverlaps.right_domination
#check CutOverlaps.both_domination
#check CutOverlaps.ratio_bound
#check CutOverlaps.Ends.good
#check CutOverlaps.Ends.cover
#check CutOverlaps.two_ends

/- Maximal inequality for nonnegative observables. -/
#check CutOverlaps.maximal_cover
#check CutOverlaps.maximal_weak

/- Future projection after independent cuts and positive conditioning. -/
#check CutOverlaps.cutFuture_ac
#check CutOverlaps.selected_ac
#check CutOverlaps.selected_ends

/- Common positions of the targets. -/
#check CutOverlaps.envelope_mean
#check CutOverlaps.sum_envelope
#check CutOverlaps.center_right
#check CutOverlaps.common_bound
#check CutOverlaps.common_mean
#check CutOverlaps.centered
#check CutOverlaps.rate_mean
#check CutOverlaps.split_rate

/- Total error for general surprises. -/
#check CutOverlaps.ledger_point
#check CutOverlaps.total_loss

/- Actual word probabilities and strict refinements. -/
#check CutOverlaps.word_mean
#check CutOverlaps.word_tail
#check CutOverlaps.tail_decay
#check CutOverlaps.light_decay
#check CutOverlaps.Tower.increment_ratio
#check CutOverlaps.Tower.difference
#check CutOverlaps.Tower.total
#check CutOverlaps.Tower.strict_count
#check CutOverlaps.dyadic_schedule
#check CutOverlaps.sum_budget

/- Discarded words and ambiguity in the stationary process. -/
#check CutOverlaps.tree_total
#check CutOverlaps.Ends.retained
#check CutOverlaps.Ends.rejected_mass
#check CutOverlaps.Ends.charging
#check CutOverlaps.allowance_limit
#check CutOverlaps.vanishing_budget

/- Finite report entropy on arbitrary measurable events. -/
#check CutOverlaps.Cells.entropy
#check CutOverlaps.Cells.normalized_entropy
#check CutOverlaps.gibbs_row
#check CutOverlaps.Cells.predict
#check CutOverlaps.Cells.gain
#check CutOverlaps.Cells.reveal
#check CutOverlaps.Cells.binary_bound
#check CutOverlaps.Cells.ambiguity_prediction
#check CutOverlaps.Cells.own_decoder
#check CutOverlaps.Cells.chain

/- Exterior observation and the actual report history. -/
#check CutOverlaps.Cells.exterior
#check CutOverlaps.Cells.outside
#check CutOverlaps.Cells.outside_chain
#check CutOverlaps.Cells.filled_exterior
#check CutOverlaps.Cells.dominated_by_target
#check CutOverlaps.Tower.initial
#check CutOverlaps.Tower.history
#check CutOverlaps.Tower.plan
#check CutOverlaps.Tower.report_lower
#check CutOverlaps.Tower.Reports.charge_bound
#check CutOverlaps.Tower.strict_sum

/- Total cost of all strict refinements from the original target reports. -/
#check CutOverlaps.Ends.report_total
#check CutOverlaps.Ends.ambiguousAt
#check CutOverlaps.Ends.treePrice
#check CutOverlaps.Ends.product_charge

/- Exterior sigma algebra, exact remote schedule and final estimate. -/
#check CutOverlaps.Cells.exterior_sigma
#check CutOverlaps.Cells.outside_formula
#check CutOverlaps.advance
#check CutOverlaps.total_drop
#check CutOverlaps.schedule_length
#check CutOverlaps.sum_price
#check CutOverlaps.Ends.dyadic
#check CutOverlaps.remote_limit
#check CutOverlaps.charge_limit
#check CutOverlaps.negligible

/- First-return witnesses and simultaneous section tests. -/
#check CutOverlaps.AllTests
#check CutOverlaps.guardSlots_card
#check CutOverlaps.guardSlots_many
#check CutOverlaps.slots_length
#check CutOverlaps.interior_after_skip
#check CutOverlaps.rate_from_bits
#check CutOverlaps.tests_decay
#check CutOverlaps.sum_tests
#check CutOverlaps.ReturnSections.probability
#check CutOverlaps.exists_firstReturn
#check CutOverlaps.Geometry.cover
#check CutOverlaps.Geometry.bound
#check CutOverlaps.Ends.tested_charge
#check CutOverlaps.choose_guard
#check CutOverlaps.common_rate

/- Word and full exterior. -/
#check CutOverlaps.split_independent
#check CutOverlaps.uniform_exterior
#check CutOverlaps.exteriorInfo_bound
#check CutOverlaps.out
#check CutOverlaps.remove_exterior

/- Products from arbitrary monoid maps and the limiting rate. -/
#check CutOverlaps.product_eq
#check CutOverlaps.product_concat
#check CutOverlaps.subadditive
#check CutOverlaps.rate_limit
#check CutOverlaps.Sampling.mk
#check CutOverlaps.Stage.mk
#check CutOverlaps.Stage.entropy_bound
#check CutOverlaps.rate_le

/- Concrete grouped spelling slots. -/
#check CutOverlaps.AllTests.pullback
#check CutOverlaps.Slots.for_blocks
#check CutOverlaps.Slots.center_preserving
#check CutOverlaps.Slots.semiconj
#check CutOverlaps.Slots.for_raw
#check CutOverlaps.Slots.raw_iff
#check CutOverlaps.Slots.window_iff
#check CutOverlaps.Slots.guard_interior
#check CutOverlaps.Slots.spelled_targets

/- The rate from the process and the remaining geometric comparisons. -/
#check CutOverlaps.Slots.draw
#check CutOverlaps.Slots.Draw.sampling
#check CutOverlaps.Slots.Input.mk
#check CutOverlaps.Slots.Comparisons
#check CutOverlaps.Slots.from_process
#check CutOverlaps.Slots.from_selection
#check CutOverlaps.Slots.fair_tested_iff
#check CutOverlaps.Slots.uniform_selection

/- The actual finite component partitions. -/
#check CutOverlaps.Components.cluster_iff
#check CutOverlaps.Components.bounded
#check CutOverlaps.Components.cutoff_eq
#check CutOverlaps.Components.report_apart
#check CutOverlaps.Components.report_close
#check CutOverlaps.Components.terminal
#check CutOverlaps.Components.Q
#check CutOverlaps.Components.Z
#check CutOverlaps.Components.finer
#check CutOverlaps.Components.resolves_Q
#check CutOverlaps.Components.terminal_Q
#check CutOverlaps.Components.apart_finer
#check CutOverlaps.Components.apart_Z
#check CutOverlaps.Components.close_Z

/- Accuracy and cancellation in the uniform metric. -/
#check CutOverlaps.Components.Action.compatible
#check CutOverlaps.Components.F₀_accuracy
#check CutOverlaps.Components.common_product
#check CutOverlaps.Components.action_bound
#check CutOverlaps.Components.suffix_close
#check CutOverlaps.Components.last_known
#check CutOverlaps.Components.single_known
#check CutOverlaps.Components.all_positions

/- Only the strict nonterminal positions require section tests. -/
#check CutOverlaps.Components.Estimates
#check CutOverlaps.Components.Requirements
#check CutOverlaps.Components.to_input
#check CutOverlaps.Components.component_rate

/- Local inverse branches and the two endpoint tests. -/
#check CutOverlaps.Components.Extension.room
#check CutOverlaps.Components.Room.internal
#check CutOverlaps.Components.Room.lift
#check CutOverlaps.Components.Room.unique
#check CutOverlaps.Components.Branch.near
#check CutOverlaps.Components.Room.branch
#check CutOverlaps.Components.Covers.power
#check CutOverlaps.Components.power_budget
#check CutOverlaps.Components.not_first
#check CutOverlaps.Components.Room.finish

/- Counting fillings of the actual slots and detecting the return. -/
#check CutOverlaps.Slots.physical_eq
#check CutOverlaps.Slots.fixed_of_reads
#check CutOverlaps.Slots.count_fiber
#check CutOverlaps.Slots.from_fillings
#check CutOverlaps.Components.successful_at
#check CutOverlaps.Components.CountsAt.tests
#check CutOverlaps.Components.CountsAt.detect
#check CutOverlaps.Components.geometry

/- Reports at ordinary and remote scales. -/
#check CutOverlaps.Components.entropy_refinement
#check CutOverlaps.Components.coarse_gap
#check CutOverlaps.Components.coarse_refines
#check CutOverlaps.Components.ExpReports.level_zero
#check CutOverlaps.Components.initial_read
#check CutOverlaps.Components.TreeAt.concrete
#check CutOverlaps.Components.assemble

/- Entropy comparison for probability and finite measures. -/
#check CutOverlaps.Cells.cross_lower
#check CutOverlaps.Cells.cross_upper
#check CutOverlaps.Cells.entropy_local
#check CutOverlaps.Cells.cmi_under
#check CutOverlaps.Cells.cmi_comparison
#check CutOverlaps.Cells.Separate.bounded

/- Coarse information, letter expansion and finite grids. -/
#check CutOverlaps.Cells.cmi_observation
#check CutOverlaps.Cells.letter_grid
#check CutOverlaps.Cells.letters
#check CutOverlaps.Cells.observation
#check CutOverlaps.Cells.word_comparison
#check CutOverlaps.Grid.Trace.price
#check CutOverlaps.Grid.Analysis.tree_cost
#check CutOverlaps.Grid.projected_bound
#check CutOverlaps.Grid.Certificate.charge
#check CutOverlaps.Grid.TestReports.tree

/- Uniform word and pair retention. -/
#check CutOverlaps.Grid.spill_price
#check CutOverlaps.Grid.Regular.word
#check CutOverlaps.Grid.Regular.pair
#check CutOverlaps.Grid.Regular.volume
#check CutOverlaps.Grid.Regular.reverse
#check CutOverlaps.Grid.independent_past
#check CutOverlaps.Grid.independent_tail
#check CutOverlaps.Grid.end_large
#check CutOverlaps.Grid.regular

/- Conditioning the actual experiment and appending a translate. -/
#check CutOverlaps.Grid.dominated_product
#check CutOverlaps.Grid.cond_product
#check CutOverlaps.Grid.Selection.mass
#check CutOverlaps.Grid.Selection.by_reference
#check CutOverlaps.Grid.Selection.by_actual
#check CutOverlaps.Grid.Selection.retained
#check CutOverlaps.Grid.Directions.future
#check CutOverlaps.Grid.Directions.past

/- Correct and incorrect tests on every retained atom. -/
#check CutOverlaps.Grid.Selection.atom_lower
#check CutOverlaps.Grid.Selection.relative_floor
#check CutOverlaps.Grid.Selection.survives
#check CutOverlaps.Grid.Selection.correct
#check CutOverlaps.Grid.Selection.incorrect
#check CutOverlaps.Grid.Selection.supported
#check CutOverlaps.Grid.Witness.certificate
#check CutOverlaps.Grid.SampleReports.tree
#check CutOverlaps.rate_from_samples

/- A uniform predictor at every binary decision. -/
#check CutOverlaps.Decision.floor_compare
#check CutOverlaps.Decision.split_gain
#check CutOverlaps.Decision.saving
#check CutOverlaps.Decision.Test.decision
#check CutOverlaps.Decision.threshold

/- Direct entropy induction and the common flag. -/
#check CutOverlaps.Decision.Tree.bound
#check CutOverlaps.Decision.Forest.price
#check CutOverlaps.Decision.remove_flag
#check CutOverlaps.Decision.Forest.common
#check CutOverlaps.Decision.Cuts.build
#check CutOverlaps.Decision.Stable.aggregate

/- One split and its test on the reference law. -/
#check CutOverlaps.Grid.Proposal.true_rate
#check CutOverlaps.Grid.Proposal.false_rate
#check CutOverlaps.Grid.Proposal.test
#check CutOverlaps.Grid.Offers.forest
#check CutOverlaps.Grid.Offers.entropy
#check CutOverlaps.Grid.Scheme.witness
#check CutOverlaps.Grid.ProposalReports.samples
#check CutOverlaps.Grid.ProposalReports.tree
#check CutOverlaps.rate_from_proposals

/- Choosing a dyadic scale and a metric component. -/
#check CutOverlaps.Components.last_span
#check CutOverlaps.Components.metric_cut
#check CutOverlaps.Decision.orient
#check CutOverlaps.Grid.Layout.band

/- The union over proposed words under one common observation. -/
#check CutOverlaps.Decision.union_price
#check CutOverlaps.Decision.AtBand.combine
#check CutOverlaps.Grid.Layout.cut
#check CutOverlaps.Grid.Pieces.offers

/- Per-proposal geometric tests and the rate comparison. -/
#check CutOverlaps.Grid.test_exponents
#check CutOverlaps.Grid.band_size
#check CutOverlaps.Grid.false_size
#check CutOverlaps.Grid.raw_band
#check CutOverlaps.Grid.Plot.trial
#check CutOverlaps.Grid.PointReports.proposals
#check CutOverlaps.Grid.PointReports.tree
#check CutOverlaps.rate_from_points

/- Finite past and stationary grid profile. -/
#check CutOverlaps.Grid.mem_history
#check CutOverlaps.Grid.history_next
#check CutOverlaps.Grid.history_time
#check CutOverlaps.Grid.history_reads
#check CutOverlaps.Grid.Scales.cost_anti
#check CutOverlaps.Grid.Scales.price_anti
#check CutOverlaps.Grid.Scales.limit
#check CutOverlaps.Grid.Scales.letter_cost
#check CutOverlaps.Grid.Scales.uniform

/- The letter trace, recovery and list prices. -/
#check CutOverlaps.Grid.static_trace
#check CutOverlaps.Grid.Trace.lift
#check CutOverlaps.Cells.Lists.price
#check CutOverlaps.Cells.Lists.rare
#check CutOverlaps.Grid.Recovery.bound
#check CutOverlaps.Grid.recovery_total

/- The comparison under fixed grid readings. -/
#check CutOverlaps.Grid.StationaryTrial.plot
#check CutOverlaps.Grid.StationaryReports.points
#check CutOverlaps.Grid.StationaryReports.tree
#check CutOverlaps.rate_from_static_grids

/- One fixed offset for all coordinates and all sparse levels. -/
#check CutOverlaps.Phase.exclusive
#check CutOverlaps.Phase.edge_sum
#check CutOverlaps.Phase.window
#check CutOverlaps.Phase.fixed
#check CutOverlaps.Phase.Coding.phase
#check CutOverlaps.Phase.Coding.Good.both

/- The translated finite grid and deterministic recovery. -/
#check CutOverlaps.Phase.no_edge
#check CutOverlaps.Phase.nested
#check CutOverlaps.Phase.Coding.scales
#check CutOverlaps.Phase.Coding.lists
#check CutOverlaps.Phase.Coding.safe_read
#check CutOverlaps.Phase.gaps
#check CutOverlaps.Phase.Coding.fixed_recoveries

/- The original map and test interfaces. -/
#check CutOverlaps.Phase.Presentation.word
#check CutOverlaps.Phase.Presentation.distortion
#check CutOverlaps.Phase.Presentation.rough
#check CutOverlaps.Decision.AtBand.fst
#check CutOverlaps.Grid.Charts.pieces
#check CutOverlaps.Phase.Trial.stationary
#check CutOverlaps.Phase.Reports.tree
#check CutOverlaps.rate_from_charts
#check CutOverlaps.rate_at_one_phase

/- Rescaling the grid for a single refinement. -/
#check CutOverlaps.First.Schedule.drop_bound
#check CutOverlaps.First.uniform
#check CutOverlaps.First.recovery
#check CutOverlaps.First.rough
#check CutOverlaps.First.Trial.stationary
#check CutOverlaps.First.Trial.retained

/- Passage from the retained law back to the process. -/
#check CutOverlaps.Components.OrdinaryReports.canonical
#check CutOverlaps.First.remove
#check CutOverlaps.First.Reports.estimate
#check CutOverlaps.First.vanishing
#check CutOverlaps.First.from_tests

/- Product labels at fixed positive exponents and exact products. -/
#check CutOverlaps.First.target_product
#check CutOverlaps.First.target_apart
#check CutOverlaps.First.Tests.control
#check CutOverlaps.First.Tests.exact_rate
#check CutOverlaps.First.AllTargets.integer
#check CutOverlaps.First.AllTargets.real
#check CutOverlaps.rate_from_ordinary

/- Coding from the one-letter maps. -/
#check CutOverlaps.Components.Shrinking.uniform
#check CutOverlaps.Components.Shrinking.converges
#check CutOverlaps.Components.Shrinking.same_seed
#check CutOverlaps.Components.Shrinking.in_closed
#check CutOverlaps.Components.Shrinking.measurable
#check CutOverlaps.Components.Shrinking.line
#check CutOverlaps.Components.Shrinking.plane
#check CutOverlaps.Components.Shrinking.axis

/- Nonvanishing and a common enlargement. -/
#check CutOverlaps.Univalent.collision
#check CutOverlaps.Univalent.coordinate
#check CutOverlaps.Univalent.derivative
#check CutOverlaps.Univalent.holomorphic
#check CutOverlaps.Components.Nonsingular.inverse
#check CutOverlaps.Components.RegularSystem.extension
#check CutOverlaps.Components.enlarge
#check CutOverlaps.Components.complex_enlargement
#check CutOverlaps.Components.real_enlargement
#check CutOverlaps.Components.interval_enlargement
#check CutOverlaps.Components.interval_margin

/- Original maps, exact labels and the two rate arguments. -/
#check CutOverlaps.Components.RegularSystem.value
#check CutOverlaps.Components.RegularSystem.close
#check CutOverlaps.Components.RegularSystem.original
#check CutOverlaps.Components.Realized.unit_interval
#check CutOverlaps.Components.Realized.plane
#check CutOverlaps.Components.Realized.axis
#check CutOverlaps.Components.Realized.label
#check CutOverlaps.Components.Realized.rate
#check CutOverlaps.Components.Realized.comparison

/- A single normalized product evaluation in each cell. -/
#check CutOverlaps.Geometric.distance
#check CutOverlaps.Geometric.gap_small
#check CutOverlaps.Geometric.gap_large
#check CutOverlaps.Geometric.ProductTests.bands
#check CutOverlaps.Geometric.charts
#check CutOverlaps.Geometric.Sample.offers

/- The two schedules and the unrestricted case. -/
#check CutOverlaps.Geometric.regular_window
#check CutOverlaps.Geometric.exact_apart
#check CutOverlaps.Geometric.exact_window
#check CutOverlaps.Geometric.first_window
#check CutOverlaps.Geometric.Sample.first
#check CutOverlaps.Geometric.Sample.remote

/- The logarithmic ratio of the two uniform norms. -/
#check CutOverlaps.Geometric.height_bound
#check CutOverlaps.Geometric.height_room
#check CutOverlaps.Geometric.localized_height
#check CutOverlaps.Geometric.ProductTests.of_height
#check CutOverlaps.Geometric.inner_le_outer
#check CutOverlaps.Geometric.outer_bound

/- Single-product tests through the entire rate argument. -/
#check CutOverlaps.Geometric.Law.first
#check CutOverlaps.Geometric.Law.remote
#check CutOverlaps.Geometric.Families.first
#check CutOverlaps.Geometric.Law.exact_tests
#check CutOverlaps.rate_from_products
#check CutOverlaps.Components.Realized.geometric

/- Prescribed residual and adaptive trials. -/
#check CutOverlaps.Avoid.shortage_cost
#check CutOverlaps.Avoid.few_good
#check CutOverlaps.Avoid.simultaneous_miss
#check CutOverlaps.Avoid.trial_length
#check CutOverlaps.Avoid.many_targets

/- Projected diameter, separated words and the exponent. -/
#check CutOverlaps.Avoid.repeat_fixed
#check CutOverlaps.Avoid.separated
#check CutOverlaps.Avoid.residual_scale
#check CutOverlaps.Avoid.radius_cost
#check CutOverlaps.Avoid.Lower.word
#check CutOverlaps.Avoid.escape
#check CutOverlaps.Avoid.trial
#check CutOverlaps.Avoid.scale_of_separated
#check CutOverlaps.Avoid.scale

/- Avoidance on the whole enlarged domain. -/
#check CutOverlaps.Avoid.small_obstacle
#check CutOverlaps.Avoid.word_event
#check CutOverlaps.Avoid.Scale.discs
#check CutOverlaps.Components.RegularSystem.outer_value
#check CutOverlaps.Components.RegularSystem.outer_shrinks
#check CutOverlaps.Components.RegularSystem.outer_moves
#check CutOverlaps.Components.RegularSystem.outer_scale
#check CutOverlaps.Components.RegularSystem.safe_iff

/- An actual block in the conditioned reference experiment. -/
#check CutOverlaps.Avoid.free_prefix
#check CutOverlaps.Avoid.experiment_initial
#check CutOverlaps.Avoid.selected_initial
#check CutOverlaps.Avoid.selected_word
#check CutOverlaps.Avoid.Scale.selected
#check CutOverlaps.Geometric.Sample.of_discs

/- Derivative decay on the whole enlargement. -/
#check CutOverlaps.Components.derivative_near
#check CutOverlaps.Components.derivative_cover
#check CutOverlaps.Components.compose_invariant
#check CutOverlaps.Components.compose_first
#check CutOverlaps.Components.RegularSystem.stays
#check CutOverlaps.Components.RegularSystem.word_diff
#check CutOverlaps.Components.RegularSystem.derivative_first
#check CutOverlaps.Components.RegularSystem.derivative_max
#check CutOverlaps.Components.RegularSystem.outer_bound
#check CutOverlaps.Components.RegularSystem.inner_slope
#check CutOverlaps.Components.RegularSystem.uniform_entry
#check CutOverlaps.Components.slope_cost
#check CutOverlaps.Components.RegularSystem.suffix_bound
#check CutOverlaps.Components.RegularSystem.decay
#check CutOverlaps.Components.RegularSystem.fixed_mem
#check CutOverlaps.Components.RegularSystem.moves_of_core

/- Height, number of disks and logarithmic derivative. -/
#check CutOverlaps.Avoid.count_discs
#check CutOverlaps.Avoid.pad_centers
#check CutOverlaps.Avoid.Scale.narrower
#check CutOverlaps.Geometric.slope_payment
#check CutOverlaps.Geometric.chain_slope
#check CutOverlaps.Geometric.contrast_diff
#check CutOverlaps.Geometric.DiscEstimates.pool
#check CutOverlaps.Geometric.inside_core
#check CutOverlaps.Geometric.PointEstimate.comp
#check CutOverlaps.Geometric.DiscEstimates.pull

/- Simultaneous localization and the true evaluation. -/
#check CutOverlaps.Geometric.OffDiscs.uniform
#check CutOverlaps.Geometric.eval_block
#check CutOverlaps.Geometric.eval_contrast
#check CutOverlaps.Geometric.norm_read
#check CutOverlaps.Geometric.Localized.evaluation

/- From individual angle tests to the original product rate. -/
#check CutOverlaps.Geometric.Probes.tests
#check CutOverlaps.Geometric.ProbeSample.sample
#check CutOverlaps.Geometric.ProbeLaw.law
#check CutOverlaps.Geometric.probe_schedule
#check CutOverlaps.Components.Realized.outer_compact
#check CutOverlaps.Components.Realized.localized

/- Heavy children and rare derivative cells. -/
#check CutOverlaps.Angles.cells_measurable
#check CutOverlaps.Angles.heavy_contains
#check CutOverlaps.Angles.heavy_measurable
#check CutOverlaps.Angles.live_ae
#check CutOverlaps.Angles.bits_tolerance
#check CutOverlaps.Angles.light_cost
#check CutOverlaps.Angles.heavy_score
#check CutOverlaps.Angles.cell_ceiling
#check CutOverlaps.Angles.heavy_cost
#check CutOverlaps.Angles.flag_cost
#check CutOverlaps.Angles.few_flagged
#check CutOverlaps.Angles.many_heavy
#check CutOverlaps.Angles.Listed.small

/- Exact disintegration inside every spelling pair. -/
#check CutOverlaps.Angles.freeze_word
#check CutOverlaps.Angles.freeze_H
#check CutOverlaps.Angles.Screening.after
#check CutOverlaps.Angles.last_mass
#check CutOverlaps.Angles.last_cut
#check CutOverlaps.Angles.measurable_frame
#check CutOverlaps.Angles.frame_eq
#check CutOverlaps.Angles.angle_probability
#check CutOverlaps.Angles.frame_distribution
#check CutOverlaps.Angles.pair_price
#check CutOverlaps.Angles.proposal_law

/- One flag for every tested scale. -/
#check CutOverlaps.Angles.row_lower
#check CutOverlaps.Angles.col_upper
#check CutOverlaps.Angles.Screen.rare
#check CutOverlaps.Angles.Screen.true_mass
#check CutOverlaps.Angles.Screen.false_mass
#check CutOverlaps.Angles.frame_word
#check CutOverlaps.Angles.frame_after
#check CutOverlaps.Angles.frame_mark
#check CutOverlaps.Angles.Screen.measurable
#check CutOverlaps.Angles.Screen.later

/- Implementing the compatibility tests and integrating them. -/
#check CutOverlaps.Angles.match_frame
#check CutOverlaps.Angles.match_self
#check CutOverlaps.Angles.match_visible
#check CutOverlaps.Angles.match_measurable
#check CutOverlaps.Angles.Draw.probability
#check CutOverlaps.Angles.Draw.flag_measurable
#check CutOverlaps.Angles.Draw.pulls
#check CutOverlaps.Angles.Draw.accept_later
#check CutOverlaps.Angles.Draw.honest
#check CutOverlaps.Angles.Draw.listed
#check CutOverlaps.Angles.Draw.accept_visible
#check CutOverlaps.Angles.Draw.payment
#check CutOverlaps.Angles.Draw.true_success
#check CutOverlaps.Angles.Draw.false_success

/- Full comparison from angular entropy and deterministic lists. -/
#check CutOverlaps.Geometric.AngleChart.probes
#check CutOverlaps.Geometric.AngleSample.probes
#check CutOverlaps.Geometric.AngleLaw.probes
#check CutOverlaps.Components.Realized.angles

/- Local counts for nearby heavy children. -/
#check CutOverlaps.Angles.heavy_child
#check CutOverlaps.Angles.child_count
#check CutOverlaps.Angles.neighbor
#check CutOverlaps.Angles.spatial_cells
#check CutOverlaps.Angles.list_cost
#check CutOverlaps.Angles.heavy_near
#check CutOverlaps.Angles.difference
#check CutOverlaps.Angles.grid_cost
#check CutOverlaps.Angles.Profile.children
#check CutOverlaps.Angles.Packing.lists

/- Choosing the exponents and paying polynomial costs. -/
#check CutOverlaps.Angles.choose_exponents
#check CutOverlaps.Angles.Exponents.margin_pos
#check CutOverlaps.Angles.Exponents.angle_budget
#check CutOverlaps.Angles.polynomial_payment
#check CutOverlaps.Angles.Exponents.angle_count
#check CutOverlaps.Angles.Exponents.coefficient
#check CutOverlaps.Angles.Exponents.list_payment
#check CutOverlaps.Angles.UniformProfile.eventual
#check CutOverlaps.Angles.Exponents.budgets

/- From individual fine cells to the rate comparison. -/
#check CutOverlaps.Angles.DerivativeDraw.draw
#check CutOverlaps.Geometric.PackedChart.chart
#check CutOverlaps.Geometric.PackedSample.angles
#check CutOverlaps.Geometric.PackedLaw.angles
#check CutOverlaps.Components.Realized.packed

/- Counting the derivative grid in a fixed number of charts. -/
#check CutOverlaps.Angles.tile_cover
#check CutOverlaps.Angles.chart_cover
#check CutOverlaps.Angles.grid_tile
#check CutOverlaps.Angles.grid_size
#check CutOverlaps.Angles.grid_compare
#check CutOverlaps.Angles.extent_lower
#check CutOverlaps.Angles.extent_mesh
#check CutOverlaps.Angles.extent_upper
#check CutOverlaps.Angles.tolerance_power
#check CutOverlaps.Angles.box_price
#check CutOverlaps.Angles.total_tiles
#check CutOverlaps.Angles.price_cell
#check CutOverlaps.Angles.local_tiles
#check CutOverlaps.Angles.global_tiles

/- Actual sampled derivatives and the linear residual. -/
#check CutOverlaps.Angles.period_add
#check CutOverlaps.Angles.linear_error
#check CutOverlaps.Angles.slope_diameter
#check CutOverlaps.Angles.point_future
#check CutOverlaps.Angles.coded_measurable
#check CutOverlaps.Angles.slope_measurable
#check CutOverlaps.Angles.Readout.same_vector
#check CutOverlaps.Angles.Readout.future
#check CutOverlaps.Angles.Readout.compare
#check CutOverlaps.Angles.Taylor.packing

/- Logarithmic modulus and principal argument on the normalized annulus. -/
#check CutOverlaps.Angles.log_half
#check CutOverlaps.Angles.live_norm
#check CutOverlaps.Angles.log_upper
#check CutOverlaps.Angles.radial_lipschitz
#check CutOverlaps.Angles.radial_bound
#check CutOverlaps.Angles.radial_scale
#check CutOverlaps.Angles.side_gap
#check CutOverlaps.Angles.chord
#check CutOverlaps.Angles.circle_distance
#check CutOverlaps.Angles.arg_lipschitz
#check CutOverlaps.Angles.arg_scale
#check CutOverlaps.Angles.Annulus.log_size
#check CutOverlaps.Angles.Annulus.log_pair
#check CutOverlaps.Angles.Annulus.line
#check CutOverlaps.Angles.Annulus.plane

/- From Taylor estimates to the rate comparison. -/
#check CutOverlaps.Angles.SlopeExperiment.draw
#check CutOverlaps.Geometric.TaylorChart.packed
#check CutOverlaps.Geometric.TaylorSample.packed
#check CutOverlaps.Geometric.TaylorLaw.packed
#check CutOverlaps.Components.Realized.taylor

/- Relative errors and secant composition. -/
#check CutOverlaps.Distortion.Relative.growth
#check CutOverlaps.Distortion.Relative.mul
#check CutOverlaps.Distortion.Relative.mono
#check CutOverlaps.Distortion.Relative.of_dist
#check CutOverlaps.Distortion.Pair.of_dist
#check CutOverlaps.Distortion.Pair.mul
#check CutOverlaps.Distortion.Pair.mono
#check CutOverlaps.Distortion.Pair.same
#check CutOverlaps.Distortion.Relative.linear
#check CutOverlaps.Distortion.secant_mul
#check CutOverlaps.Distortion.distance
#check CutOverlaps.Distortion.chain
#check CutOverlaps.Distortion.identity
#check CutOverlaps.Distortion.to_secant
#check CutOverlaps.Distortion.Step.mono
#check CutOverlaps.Distortion.Step.contracts
#check CutOverlaps.Distortion.Step.minimum
#check CutOverlaps.Distortion.Step.relative

/- Local differentiability and uniform estimates on arbitrary compact sets. -/
#check CutOverlaps.Distortion.ball_error
#check CutOverlaps.Distortion.near_diagonal
#check CutOverlaps.Distortion.off_diagonal
#check CutOverlaps.Distortion.on_diagonal
#check CutOverlaps.Distortion.continuous_sec
#check CutOverlaps.Distortion.nearby_error
#check CutOverlaps.Distortion.step_near
#check CutOverlaps.Distortion.uniform_secant
#check CutOverlaps.Distortion.common
#check CutOverlaps.Distortion.analytic

/- The uniform word bounds. -/
#check CutOverlaps.Distortion.Data.rate_nonneg
#check CutOverlaps.Distortion.Data.payment
#check CutOverlaps.Distortion.Data.derivative
#check CutOverlaps.Distortion.Data.all_words
#check CutOverlaps.Distortion.Data.derivative_lower
#check CutOverlaps.Distortion.Data.derivative_upper
#check CutOverlaps.Distortion.Data.large
#check CutOverlaps.Distortion.Data.loss_nn
#check CutOverlaps.Distortion.Data.estimate
#check CutOverlaps.Distortion.Data.secants
#check CutOverlaps.Distortion.Data.derivatives
#check CutOverlaps.Distortion.Data.quadratic
#check CutOverlaps.Distortion.Data.bilipschitz

/- Canonical scale and annulus of derivative values. -/
#check CutOverlaps.Distortion.two_pos
#check CutOverlaps.Distortion.floor_bound
#check CutOverlaps.Distortion.scaled_index
#check CutOverlaps.Distortion.index_bound
#check CutOverlaps.Distortion.in_core
#check CutOverlaps.Distortion.Data.norm_range
#check CutOverlaps.Distortion.Data.index_range
#check CutOverlaps.Distortion.Data.normalized
#check CutOverlaps.Distortion.Data.annulus
#check CutOverlaps.Distortion.standard_line
#check CutOverlaps.Distortion.standard_plane
#check CutOverlaps.Distortion.Data.bands

/- Rate comparison without additional rank or annulus hypotheses. -/
#check CutOverlaps.Geometric.DyadicDraw.sample
#check CutOverlaps.Geometric.DyadicChart.taylor
#check CutOverlaps.Geometric.DyadicSample.taylor
#check CutOverlaps.Geometric.DyadicLaw.taylor
#check CutOverlaps.Components.Realized.dyadic

/- Uniform oscillation on the connected carrier. -/
#check CutOverlaps.Amplitude.Controlled.ball
#check CutOverlaps.Amplitude.Controlled.adjacent
#check CutOverlaps.Amplitude.uniform_ball
#check CutOverlaps.Amplitude.Ratio.mono
#check CutOverlaps.Amplitude.Ratio.symm
#check CutOverlaps.Amplitude.Ratio.trans
#check CutOverlaps.Amplitude.extend_ratio
#check CutOverlaps.Amplitude.propagation
#check CutOverlaps.Amplitude.uniform
#check CutOverlaps.Amplitude.Estimates.mono
#check CutOverlaps.Amplitude.bounded
#check CutOverlaps.Amplitude.controlled

/- Linearization with two separate error tolerances. -/
#check CutOverlaps.Amplitude.positions
#check CutOverlaps.Amplitude.residual_cost
#check CutOverlaps.Amplitude.denominator
#check CutOverlaps.Amplitude.clear
#check CutOverlaps.Amplitude.clear_residual
#check CutOverlaps.Amplitude.target_diff
#check CutOverlaps.Amplitude.Test.location
#check CutOverlaps.Amplitude.Test.residual

/- Evaluation of the true and proposed frames. -/
#check CutOverlaps.TestGeometry.maps_agree
#check CutOverlaps.TestGeometry.compose_add
#check CutOverlaps.TestGeometry.read_product
#check CutOverlaps.TestGeometry.shifted
#check CutOverlaps.TestGeometry.join
#check CutOverlaps.TestGeometry.frame_head
#check CutOverlaps.TestGeometry.frame_middle
#check CutOverlaps.TestGeometry.read_tail
#check CutOverlaps.TestGeometry.frame_value
#check CutOverlaps.TestGeometry.match_accuracy

/- Scale from a two-site estimate on an accurate report cell. -/
#check CutOverlaps.TestGeometry.Comparable.symm
#check CutOverlaps.TestGeometry.Comparable.mono
#check CutOverlaps.TestGeometry.Comparable.trans
#check CutOverlaps.TestGeometry.Comparable.mul
#check CutOverlaps.TestGeometry.Comparable.scale
#check CutOverlaps.TestGeometry.Comparable.scale_right
#check CutOverlaps.TestGeometry.Comparable.normalize
#check CutOverlaps.TestGeometry.cancel_period
#check CutOverlaps.TestGeometry.secant_side
#check CutOverlaps.TestGeometry.floor_derivative
#check CutOverlaps.TestGeometry.threshold
#check CutOverlaps.TestGeometry.compare_at
#check CutOverlaps.TestGeometry.anchor_bounds
#check CutOverlaps.TestGeometry.at_sites
#check CutOverlaps.TestGeometry.comp_deriv
#check CutOverlaps.TestGeometry.outer_scale
#check CutOverlaps.TestGeometry.whole_scale
#check CutOverlaps.TestGeometry.spatial
#check CutOverlaps.TestGeometry.linear

/- Payment of both observation errors and the common target. -/
#check CutOverlaps.TestGeometry.mesh_mono
#check CutOverlaps.TestGeometry.expand_period
#check CutOverlaps.TestGeometry.scaled_gap
#check CutOverlaps.TestGeometry.scale_error
#check CutOverlaps.TestGeometry.pay_error
#check CutOverlaps.TestGeometry.Window.inverse
#check CutOverlaps.TestGeometry.Window.center
#check CutOverlaps.TestGeometry.Window.shifted
#check CutOverlaps.TestGeometry.Window.error
#check CutOverlaps.TestGeometry.Window.proposal
#check CutOverlaps.TestGeometry.Window.move
#check CutOverlaps.TestGeometry.cost_bounds
#check CutOverlaps.TestGeometry.mismatch
#check CutOverlaps.TestGeometry.Window.taylor

/- All proposals on an accurate report cell. -/
#check CutOverlaps.TestGeometry.read_close
#check CutOverlaps.TestGeometry.report_scale
#check CutOverlaps.TestGeometry.reverse_relevant
#check CutOverlaps.TestGeometry.chart
#check CutOverlaps.TestGeometry.prices
#check CutOverlaps.TestGeometry.two_sites
#check CutOverlaps.TestGeometry.layer_price
#check CutOverlaps.TestGeometry.mesh_eventually
#check CutOverlaps.TestGeometry.choice
#check CutOverlaps.TestGeometry.enlarging

/- Sampled angular entropy and grid tests. -/
#check CutOverlaps.Geometric.AngularDraw.dyadic
#check CutOverlaps.Geometric.AngularInput.sequence
#check CutOverlaps.Geometric.AngularInput.law

/- From angular entropy to the conditional product rate. -/
#check CutOverlaps.Components.Realized.angular

/- A point and all its measurable finite readings. -/
#check CutOverlaps.Observation.combine
#check CutOverlaps.Observation.cost_nonneg
#check CutOverlaps.Observation.cost_le
#check CutOverlaps.Observation.near_cost
#check CutOverlaps.Observation.le_cost
#check CutOverlaps.Observation.chain
#check CutOverlaps.Observation.decompose
#check CutOverlaps.Observation.stationary
#check CutOverlaps.Observation.common_reading
#check CutOverlaps.Observation.read_branch
#check CutOverlaps.Observation.branch_cost
#check CutOverlaps.Observation.branch_eq
#check CutOverlaps.Observation.moved_zero
#check CutOverlaps.Observation.before
#check CutOverlaps.Observation.end_letter
#check CutOverlaps.Observation.alone_nonneg
#check CutOverlaps.Observation.alone_read
#check CutOverlaps.Observation.alone_le
#check CutOverlaps.Observation.tail_exterior
#check CutOverlaps.Observation.tail_le
#check CutOverlaps.Observation.tail_limit

/- Coded point, tail, and exact product information. -/
#check CutOverlaps.Phase.Presentation.moved_succ
#check CutOverlaps.Phase.Presentation.injective_word
#check CutOverlaps.Phase.Presentation.last_letter
#check CutOverlaps.Phase.Presentation.first_word
#check CutOverlaps.Phase.Presentation.increment_succ
#check CutOverlaps.Phase.Presentation.telescope
#check CutOverlaps.Phase.Presentation.reads_future
#check CutOverlaps.Phase.Presentation.info_eq
#check CutOverlaps.Phase.Presentation.info_limit
#check CutOverlaps.Phase.Presentation.projection_nonneg
#check CutOverlaps.Phase.Presentation.cost_product
#check CutOverlaps.Phase.Presentation.projection_block
#check CutOverlaps.Phase.Presentation.projection_rate

/- Arbitrarily fine starting grids and two local list sizes. -/
#check CutOverlaps.Phase.Presentation.coordinate
#check CutOverlaps.Phase.Presentation.grid_reading
#check CutOverlaps.Phase.Presentation.window
#check CutOverlaps.Phase.Presentation.full_price
#check CutOverlaps.Phase.Presentation.tail_distance
#check CutOverlaps.Phase.Presentation.shallow
#check CutOverlaps.Phase.Presentation.deep
#check CutOverlaps.Phase.Presentation.wide_list
#check CutOverlaps.Phase.Presentation.narrow_list
#check CutOverlaps.Phase.Presentation.output_price
#check CutOverlaps.Phase.Presentation.profile_cost

/- Local entropy on an event. -/
#check CutOverlaps.Cells.price_on

/- Strict sub-mean and super-mean slopes on a single large set. -/
#check CutOverlaps.Drift.step
#check CutOverlaps.Drift.invariant
#check CutOverlaps.Drift.measurable
#check CutOverlaps.Drift.null
#check CutOverlaps.Drift.uniform_upper
#check CutOverlaps.Drift.uniform_lower

/- Lyapunov sums on coded paths. -/
#check CutOverlaps.Phase.Presentation.derivative_range
#check CutOverlaps.Phase.Presentation.speed_range
#check CutOverlaps.Phase.Presentation.measurable_speed
#check CutOverlaps.Phase.Presentation.integrable_speed
#check CutOverlaps.Phase.Presentation.lyapunov_positive
#check CutOverlaps.Phase.Presentation.step_at
#check CutOverlaps.Phase.Presentation.speed_step
#check CutOverlaps.Phase.Presentation.exact_sum
#check CutOverlaps.Phase.Presentation.derivative_test
#check CutOverlaps.Phase.Presentation.fast_prefix
#check CutOverlaps.Phase.Presentation.simultaneous_prefixes

/- Losses and rounding of the block length. -/
#check CutOverlaps.ProfileArithmetic.choose_loss
#check CutOverlaps.ProfileArithmetic.choose_prefix

/- Unconditional projection lower bound and entropy increment profile. -/
#check CutOverlaps.Phase.Presentation.on_core
#check CutOverlaps.Phase.Presentation.injective_inner
#check CutOverlaps.Phase.Presentation.projection_bounds
#check CutOverlaps.Phase.Presentation.entropy_profile

/- Conditional equality of the exact product rate and projection entropy. -/
#check CutOverlaps.Components.Realized.projected
#check CutOverlaps.Components.Realized.equality

/- Compact trimming and decoding of finite readings. -/
#check CutOverlaps.Cells.trim_set
#check CutOverlaps.Cells.trim_flag
#check CutOverlaps.Cells.trim_finite
#check CutOverlaps.Cells.trim_reading
#check CutOverlaps.Cells.decoded_price
#check CutOverlaps.Cells.reading_list
#check CutOverlaps.Cells.two_bits

/- Uniform precision for each fixed reading. -/
#check CutOverlaps.Phase.Presentation.derivative_reverse
#check CutOverlaps.Phase.Presentation.recovered
#check CutOverlaps.Phase.Presentation.recover_at
#check CutOverlaps.Phase.Presentation.recovery_budget
#check CutOverlaps.Phase.Presentation.decode_reading
#check CutOverlaps.Phase.Presentation.witness

/- Marginal law of the tail point. -/
#check CutOverlaps.Observation.moved_mass

/- Entropy and information of consecutive blocks. -/
#check CutOverlaps.Chunk.at_start
#check CutOverlaps.Chunk.before
#check CutOverlaps.Chunk.split
#check CutOverlaps.Chunk.add
#check CutOverlaps.Chunk.increment
#check CutOverlaps.Chunk.total

/- Slope and rounding for ordinary and event entropy. -/
#check CutOverlaps.ProfileArithmetic.slopes
#check CutOverlaps.ProfileArithmetic.chunk_size
#check CutOverlaps.ProfileArithmetic.chunks
#check CutOverlaps.ProfileArithmetic.small_charge
#check CutOverlaps.ProfileArithmetic.spread_charge

/- Grid entropy dimension and ambient bound. -/
#check CutOverlaps.Phase.Presentation.chunk_increment
#check CutOverlaps.Phase.Presentation.grid_lower
#check CutOverlaps.Phase.Presentation.grid_limit
#check CutOverlaps.Phase.Presentation.ratio_cap

/- Grid upper bound. -/
#check CutOverlaps.Phase.Coding.grid_upper

/- Localized chain rule, cost, and finite scores. -/
#check CutOverlaps.Cells.slice_chain
#check CutOverlaps.Cells.slice_le
#check CutOverlaps.Cells.slice_predict
#check CutOverlaps.Cells.split_loss
#check CutOverlaps.Cells.measurable_value
#check CutOverlaps.Cells.bounded_value
#check CutOverlaps.Cells.measurable_score
#check CutOverlaps.Cells.bounded_score

/- Localized information of consecutive blocks. -/
#check CutOverlaps.Chunk.join_words
#check CutOverlaps.Chunk.empty
#check CutOverlaps.Chunk.ceiling
#check CutOverlaps.Chunk.reward_integrable
#check CutOverlaps.Chunk.reward_mean
#check CutOverlaps.Chunk.reward_shift
#check CutOverlaps.Chunk.localized_step
#check CutOverlaps.Chunk.reward_measurable
#check CutOverlaps.Chunk.reward_bounded
#check CutOverlaps.Chunk.localized_total
#check CutOverlaps.Chunk.local_mean

/- Ergodic averages tested against arbitrary events. -/
#check CutOverlaps.Drift.total_integrable
#check CutOverlaps.Drift.event_lower

/- From one-sided event estimates to convergence in mean. -/
#check CutOverlaps.deviation
#check CutOverlaps.normalized_deviation

/- Grid information on all events. -/
#check CutOverlaps.Phase.Presentation.local_block
#check CutOverlaps.Phase.Presentation.local_grid_lower
#check CutOverlaps.Phase.Presentation.event_estimate
#check CutOverlaps.Phase.Presentation.information_limit

/- Capped entropy and information formula. -/
#check CutOverlaps.Components.Realized.capped
#check CutOverlaps.Components.Realized.capped_information

/- Finite rows and pointwise scores. -/
#check CutOverlaps.Cells.Known.mono
#check CutOverlaps.Cells.Known.measurable
#check CutOverlaps.Cells.Known.integrable
#check CutOverlaps.Cells.Known.const
#check CutOverlaps.Cells.Known.mul
#check CutOverlaps.Cells.Known.sub
#check CutOverlaps.Cells.Known.comp
#check CutOverlaps.Cells.Known.score
#check CutOverlaps.Cells.fraction_known
#check CutOverlaps.Cells.chance_known
#check CutOverlaps.Cells.fraction_nonneg
#check CutOverlaps.Cells.fraction_sum
#check CutOverlaps.Cells.fraction_le_one
#check CutOverlaps.Cells.live_chance
#check CutOverlaps.Cells.score_chance
#check CutOverlaps.Cells.score_nonnegative

/- One forecast and a sequence of forecasts. -/
#check CutOverlaps.Cells.code_bits
#check CutOverlaps.Cells.code_pos
#check CutOverlaps.Cells.Quote.known
#check CutOverlaps.Cells.Quote.exact_row
#check CutOverlaps.Cells.positive_payment
#check CutOverlaps.Cells.Quote.row
#check CutOverlaps.Cells.Quote.weighted
#check CutOverlaps.Cells.wealth_succ
#check CutOverlaps.Cells.quote_bound
#check CutOverlaps.Cells.quote_moment

/- Exponential moments for varying observations. -/
#check CutOverlaps.Moment.mono
#check CutOverlaps.Moment.tail
#check CutOverlaps.geometric_exception
#check CutOverlaps.Moment.eventual
#check CutOverlaps.Moment.fixed

/- Approximate recovery of a finite history. -/
#check CutOverlaps.Cells.sample_good
#check CutOverlaps.Cells.forecast_constant
#check CutOverlaps.Cells.forecast_floor
#check CutOverlaps.Cells.Quote.guess
#check CutOverlaps.Cells.bit_order
#check CutOverlaps.Cells.ask_le
#check CutOverlaps.Cells.ask_exact
#check CutOverlaps.Cells.ask_error

/- Conditional spelling information along a path. -/
#check CutOverlaps.Information.reveal
#check CutOverlaps.Information.zero
#check CutOverlaps.Information.step
#check CutOverlaps.Information.add
#check CutOverlaps.Information.strong_history
#check CutOverlaps.Information.letter_card
#check CutOverlaps.Information.weak_history

/- Uniform control of later conditional fractions. -/
#check CutOverlaps.Cells.coefficient
#check CutOverlaps.Cells.Known.fraction_mean
#check CutOverlaps.Cells.Event.measurable
#check CutOverlaps.Cells.Event.mono
#check CutOverlaps.Cells.Event.known
#check CutOverlaps.Cells.Known.orthogonal
#check CutOverlaps.Cells.Event.orthogonal
#check CutOverlaps.Cells.Known.square
#check CutOverlaps.Cells.Event.variance
#check CutOverlaps.Cells.fraction_difference
#check CutOverlaps.Cells.rising_event
#check CutOverlaps.Cells.rising_bound
#check CutOverlaps.Cells.energy_mono
#check CutOverlaps.Cells.energy_bounded
#check CutOverlaps.Cells.excursion_small
#check CutOverlaps.Cells.stable_chance

/- A bounded lower approximation on all later histories. -/
#check CutOverlaps.Cells.inverse_chance
#check CutOverlaps.Cells.smooth_price
#check CutOverlaps.Cells.soft_known
#check CutOverlaps.Cells.soft_mean
#check CutOverlaps.Cells.soft_cap
#check CutOverlaps.Cells.soft_restrict
#check CutOverlaps.Cells.floor_budget
#check CutOverlaps.Cells.stable_floor

/- Pointwise drift. -/
#check CutOverlaps.Drift.point_upper
#check CutOverlaps.Drift.point_lower
#check CutOverlaps.Drift.path_total

/- Two conditional information inequalities. -/
#check CutOverlaps.Information.Short.plus
#check CutOverlaps.Information.Short.charge
#check CutOverlaps.Information.charge_initial
#check CutOverlaps.Information.at_time
#check CutOverlaps.Information.simultaneously
#check CutOverlaps.Information.fine_history
#check CutOverlaps.Information.choose_smoothing
#check CutOverlaps.Information.mean_clip
#check CutOverlaps.Information.letter_upper
#check CutOverlaps.Information.failures
#check CutOverlaps.Information.Readable.upper

/- Rates from the finite past. -/
#check CutOverlaps.Information.ordinary_below
#check CutOverlaps.Information.observed_below
#check CutOverlaps.Information.source_limit
#check CutOverlaps.Information.hidden_limit
#check CutOverlaps.Information.observed_price
#check CutOverlaps.Information.ordinary_step
#check CutOverlaps.Information.source_zero
#check CutOverlaps.Information.observed_zero
#check CutOverlaps.Information.ordinary_rate

/- Rates and projection entropy. -/
#check CutOverlaps.Phase.Presentation.hidden_step
#check CutOverlaps.Phase.Presentation.hidden_rate
#check CutOverlaps.Phase.Presentation.history_identity

/- Pointwise spelling information. -/
#check CutOverlaps.Information.past_readable
#check CutOverlaps.Information.source_upper
#check CutOverlaps.Information.source_lower
#check CutOverlaps.Information.almost_limit
#check CutOverlaps.Information.spelling

/- A square-root delay for arbitrary finite observations. -/
#check CutOverlaps.Information.joint_reads
#check CutOverlaps.Information.later_targets
#check CutOverlaps.Information.later_schedule
#check CutOverlaps.Information.after_letter
#check CutOverlaps.Information.after_word
#check CutOverlaps.Information.sqrt_short
#check CutOverlaps.Information.sqrt_delay
#check CutOverlaps.Information.reading_inc
#check CutOverlaps.Information.moved_reading
#check CutOverlaps.Information.reading_grows
#check CutOverlaps.Information.reading_sees
#check CutOverlaps.Information.reading_price
#check CutOverlaps.Information.observed_lower

/- Pointwise hidden information in fine grids. -/
#check CutOverlaps.Phase.Presentation.grid_history
#check CutOverlaps.Phase.Presentation.hidden_lower
#check CutOverlaps.Phase.Presentation.hidden_upper
#check CutOverlaps.Phase.Presentation.hidden_information

/- Short rows and bounded overlap. -/
#check CutOverlaps.Cells.ShortRows.quote
#check CutOverlaps.Cells.ShortRows.moment
#check CutOverlaps.Cells.rows_eventual
#check CutOverlaps.Cells.mass_of_overlap
#check CutOverlaps.Cells.enlarged_moment

/- Two grid slopes. -/
#check CutOverlaps.Phase.Presentation.prefix_rows
#check CutOverlaps.Phase.Presentation.row_information
#check CutOverlaps.Phase.Presentation.surprise_identity
#check CutOverlaps.Phase.Presentation.fine_slope
#check CutOverlaps.Phase.Presentation.coarse_slope

/- Rounding word lengths into grid levels. -/
#check CutOverlaps.ProfileArithmetic.ceil_lower
#check CutOverlaps.ProfileArithmetic.floor_upper
#check CutOverlaps.ProfileArithmetic.upper_slopes

/- Pointwise grid and dyadic ball information. -/
#check CutOverlaps.Phase.Presentation.surprise_monotone
#check CutOverlaps.Phase.Presentation.grid_point_lower
#check CutOverlaps.Phase.Presentation.grid_point_upper
#check CutOverlaps.Phase.Presentation.almost_grid
#check CutOverlaps.Phase.Presentation.tube_self
#check CutOverlaps.Phase.Presentation.tube_contains
#check CutOverlaps.Phase.Presentation.tube_sum
#check CutOverlaps.Phase.Presentation.tube_price
#check CutOverlaps.Phase.Presentation.fine_inside
#check CutOverlaps.Phase.Presentation.balls_positive
#check CutOverlaps.Phase.Presentation.dyadic_balls

/- Every radius and almost every center. -/
#check CutOverlaps.Ball.order
#check CutOverlaps.Ball.bracket
#check CutOverlaps.Ball.ratio_logs
#check CutOverlaps.Ball.all_radii
#check CutOverlaps.Ball.exact_of_dyadic
#check CutOverlaps.Ball.measurable_mass
#check CutOverlaps.Ball.measurable_dyadic

/- Output measure and exact dimensionality. -/
#check CutOverlaps.Phase.Presentation.image_probability
#check CutOverlaps.Phase.Presentation.image_ball
#check CutOverlaps.Phase.Presentation.exact_point

/- Exact dimensionality with the capped product-rate formula. -/
#check CutOverlaps.Components.Realized.exact_dimension

/- Finite packings and scales. -/
#check CutOverlaps.Ball.packing_price
#check CutOverlaps.Ball.packing_bound
#check CutOverlaps.Ball.packing_cover
#check CutOverlaps.Ball.period_power
#check CutOverlaps.Ball.period_double
#check CutOverlaps.Ball.period_four
#check CutOverlaps.Ball.periods_zero
#check CutOverlaps.Ball.diameter_double
#check CutOverlaps.Ball.Dyadic.tiny
#check CutOverlaps.Ball.Dyadic.heavy

/- Upper and lower Hausdorff estimates. -/
#check CutOverlaps.Ball.cover_charge
#check CutOverlaps.Ball.heavy_cover
#check CutOverlaps.Ball.charge_near
#check CutOverlaps.Ball.charge_measure
#check CutOverlaps.Ball.dimension_upper
#check CutOverlaps.Ball.absolute
#check CutOverlaps.Ball.dimension_lower
#check CutOverlaps.Ball.support_dimension

/- Both measure dimensions. -/
#check CutOverlaps.Ball.full_nonzero
#check CutOverlaps.Ball.lower_le_upper
#check CutOverlaps.Ball.hausdorff

/- Hausdorff dimension of the output law. -/
#check CutOverlaps.Phase.Presentation.image_hausdorff

/- The two dimensions and the capped product rate. -/
#check CutOverlaps.Components.Realized.hausdorff_dimension

/- Independent stationary pieces. -/
#check CutOverlaps.Angles.stitch_block
#check CutOverlaps.Angles.stitch_measurable
#check CutOverlaps.Angles.marginal_at
#check CutOverlaps.Angles.initial_piece
#check CutOverlaps.Angles.pieces_at
#check CutOverlaps.Angles.pieces_probability
#check CutOverlaps.Angles.locations_first

/- Singleton cells off the retained set. -/
#check CutOverlaps.Cells.isolate_score
#check CutOverlaps.Cells.isolate_entropy
#check CutOverlaps.Cells.accepted_entropy

/- Screening a word on the path. -/
#check CutOverlaps.Angles.ends_here
#check CutOverlaps.Angles.screen_measurable
#check CutOverlaps.Angles.screen_reads
#check CutOverlaps.Angles.screen_mass
#check CutOverlaps.Angles.screen_law

/- From one finite experiment to all prefixes. -/
#check CutOverlaps.Geometric.Together.tight
#check CutOverlaps.Geometric.WordExperiment.at_prefix
#check CutOverlaps.Geometric.FiniteAngles.angular

/- Reading the experiment at zero. -/
#check CutOverlaps.Angles.same_cuts
#check CutOverlaps.Angles.last_piece
#check CutOverlaps.Angles.positions_match
#check CutOverlaps.Angles.whole_reading
#check CutOverlaps.Angles.screen_project
#check CutOverlaps.Angles.read_conditioned

/- Word and path formulations. -/
#check CutOverlaps.Geometric.AngularDraw.at_origin
#check CutOverlaps.Geometric.AtOrigin.finite
#check CutOverlaps.Geometric.AngularInput.origin
#check CutOverlaps.Geometric.angular_iff_words
#check CutOverlaps.Geometric.angular_iff_origin

/- Uniformly small events on screened words. -/
#check CutOverlaps.Angles.sample_small
#check CutOverlaps.Angles.retained_small

/- Two-sided estimates on all finite histories. -/
#check CutOverlaps.Continuations.row_measurable
#check CutOverlaps.Continuations.row_earlier
#check CutOverlaps.Continuations.independent
#check CutOverlaps.Continuations.cut_tail
#check CutOverlaps.Continuations.endpoints
#check CutOverlaps.Continuations.sparse_set
#check CutOverlaps.Continuations.simultaneous
#check CutOverlaps.Continuations.row_pull
#check CutOverlaps.Continuations.cylinder_pull
#check CutOverlaps.Continuations.initial_later
#check CutOverlaps.Continuations.supplies
#check CutOverlaps.Continuations.all_prefixes

/- Counting bad crossings. -/
#check CutOverlaps.Continuations.near
#check CutOverlaps.Continuations.multiplicity
#check CutOverlaps.Continuations.waste_nonnegative
#check CutOverlaps.Continuations.stop_cost
#check CutOverlaps.Continuations.Sparse.budget
#check CutOverlaps.Continuations.every_stop

/- Actual derivatives and their first threshold crossings. -/
#check CutOverlaps.Continuations.scale_depends
#check CutOverlaps.Continuations.scale_point
#check CutOverlaps.Continuations.scale_bounds
#check CutOverlaps.Continuations.scale_upper
#check CutOverlaps.Continuations.scale_lower
#check CutOverlaps.Continuations.derivative_drop
#check CutOverlaps.Continuations.stopped
#check CutOverlaps.Continuations.first_crossing
#check CutOverlaps.Continuations.failed_le
#check CutOverlaps.Continuations.initial
#check CutOverlaps.Continuations.not_yet
#check CutOverlaps.Continuations.linear_window
#check CutOverlaps.Continuations.first_seen
#check CutOverlaps.Continuations.stop_depends

/- Stopped cylinders and uniform exceptional fractions. -/
#check CutOverlaps.Continuations.prefix_identical
#check CutOverlaps.Continuations.stopped_cylinder
#check CutOverlaps.Continuations.at_stop
#check CutOverlaps.Continuations.failed_depends
#check CutOverlaps.Continuations.mean_count
#check CutOverlaps.Continuations.mean_failures
#check CutOverlaps.Continuations.fixed_window
#check CutOverlaps.Continuations.choose_frequency
#check CutOverlaps.Continuations.derivative_stops

/- The measure dimensions given finite angular experiments. -/
#check CutOverlaps.Components.Realized.finite_dimension

/- Normalized logarithm and a zero-free disk. -/
#check CutOverlaps.Zeros.logarithm
#check CutOverlaps.Zeros.centered_bound
#check CutOverlaps.Zeros.derivative_bound
#check CutOverlaps.Zeros.budget_exp
#check CutOverlaps.Zeros.budget_pos
#check CutOverlaps.Zeros.budget_le
#check CutOverlaps.Zeros.zero_free

/- Removing zeros by the maximum principle. -/
#check CutOverlaps.Zeros.factor_out
#check CutOverlaps.Zeros.factored_norm
#check CutOverlaps.Zeros.factored_log
#check CutOverlaps.Zeros.outer_ring
#check CutOverlaps.Zeros.peel_boundary
#check CutOverlaps.Zeros.peel
#check CutOverlaps.Zeros.free_protected
#check CutOverlaps.Zeros.Protected.restore
#check CutOverlaps.Zeros.local_zeros

/- An integer three-radius estimate and propagation. -/
#check CutOverlaps.Zeros.ring_subset
#check CutOverlaps.Zeros.ring_boundary
#check CutOverlaps.Zeros.annular_quotient
#check CutOverlaps.Zeros.middle_decay
#check CutOverlaps.Zeros.Peak.more
#check CutOverlaps.Zeros.carry
#check CutOverlaps.Zeros.Chain.symm
#check CutOverlaps.Zeros.Chain.more
#check CutOverlaps.Zeros.Chain.trans
#check CutOverlaps.Zeros.short
#check CutOverlaps.Zeros.connected
#check CutOverlaps.Zeros.uniform_chain

/- A finite family of centers valid for every small radius. -/
#check CutOverlaps.Zeros.Protected.at_peak
#check CutOverlaps.Zeros.disc_at_peak
#check CutOverlaps.Zeros.layout
#check CutOverlaps.Zeros.Layout.discs

/- Actual norm ratios and local loss constants. -/
#check CutOverlaps.Zeros.outer_value
#check CutOverlaps.Zeros.growth_rank
#check CutOverlaps.Zeros.bounded_contrast
#check CutOverlaps.Zeros.inner_peak
#check CutOverlaps.Zeros.modulus_price
#check CutOverlaps.Zeros.slope_price
#check CutOverlaps.Zeros.price_rank
#check CutOverlaps.Zeros.budget_rank
#check CutOverlaps.Zeros.cardinal_rank

/- Analytic single-difference theorem. -/
#check CutOverlaps.Zeros.Layout.resolved
#check CutOverlaps.Zeros.analytic_centers
#check CutOverlaps.Zeros.off_discs

/- The complex-domain formula with three subcritical inputs. -/
#check CutOverlaps.Components.Realized.holomorphic_dimension
#check CutOverlaps.Components.Realized.plane_dimension
#check CutOverlaps.Components.Realized.axis_dimension

/- Complexification of each real germ. -/
#check CutOverlaps.Lift.series_norm
#check CutOverlaps.Lift.radius
#check CutOverlaps.Lift.real_term
#check CutOverlaps.Lift.local_disk
#check CutOverlaps.Lift.often
#check CutOverlaps.Lift.shadow
#check CutOverlaps.Lift.compatible
#check CutOverlaps.Lift.germ_union
#check CutOverlaps.Lift.lift

/- A univalent strictly contracting tube. -/
#check CutOverlaps.Lift.pair_near
#check CutOverlaps.Lift.neighborhood
#check CutOverlaps.Lift.tube
#check CutOverlaps.Lift.line_compact
#check CutOverlaps.Lift.line_convex
#check CutOverlaps.Lift.line_live
#check CutOverlaps.Lift.line_real
#check CutOverlaps.Lift.trace
#check CutOverlaps.Lift.Trace.forward
#check CutOverlaps.Lift.Trace.moves
#check CutOverlaps.Lift.Trace.derivative
#check CutOverlaps.Lift.Trace.pairs

/- Exact words and derivatives on the original interval. -/
#check CutOverlaps.Lift.Trace.words
#check CutOverlaps.Lift.Aligned.mem
#check CutOverlaps.Lift.Aligned.derivative
#check CutOverlaps.Lift.Aligned.same
#check CutOverlaps.Lift.Aligned.labels
#check CutOverlaps.Lift.Aligned.rate

/- Identification of points, Lyapunov exponent and projection entropy. -/
#check CutOverlaps.Lift.Aligned.point
#check CutOverlaps.Lift.Aligned.near
#check CutOverlaps.Lift.Aligned.speed
#check CutOverlaps.Lift.Aligned.lyapunov
#check CutOverlaps.Lift.Aligned.ratio
#check CutOverlaps.Lift.Aligned.entropy

/- Equivalence of the two finite derivative experiments. -/
#check CutOverlaps.Lift.Aligned.separation
#check CutOverlaps.Lift.Aligned.vectors
#check CutOverlaps.Lift.Aligned.derivative_cells
#check CutOverlaps.Lift.Aligned.localization
#check CutOverlaps.Lift.Aligned.experiment
#check CutOverlaps.Lift.Aligned.angles

/- The two subcritical comparison tests on the enlargement. -/
#check CutOverlaps.Lift.Aligned.identify
#check CutOverlaps.Lift.Aligned.formula

/- The original real formula and interval constructors. -/
#check CutOverlaps.Components.Realized.interval_formula
#check CutOverlaps.Components.Realized.interval_dimension
#check CutOverlaps.Components.Realized.unit_interval_dimension

/- Uniform sampling of monic polynomials on a real segment. -/
#check CutOverlaps.Segment.grid_sample
#check CutOverlaps.Segment.factorial_sample
#check CutOverlaps.Segment.spaced_sample
#check CutOverlaps.Segment.cost_ge
#check CutOverlaps.Segment.sample_price
#check CutOverlaps.Segment.sample

/- The local polynomial with multiplicities. -/
#check CutOverlaps.Segment.constant
#check CutOverlaps.Segment.Shield.insert
#check CutOverlaps.Segment.shield
#check CutOverlaps.Segment.to_dyadic
#check CutOverlaps.Segment.polynomial_price
#check CutOverlaps.Segment.real_peak

/- Linear precision loss under analytic continuation. -/
#check CutOverlaps.Segment.interval_piece
#check CutOverlaps.Segment.initial_rank
#check CutOverlaps.Segment.excessive
#check CutOverlaps.Segment.propagate

/- Ordinary reports on the original interval. -/
#check CutOverlaps.Lift.contrast_bound
#check CutOverlaps.Lift.Aligned.lift_accuracy
#check CutOverlaps.Lift.Aligned.restrict_accuracy
#check CutOverlaps.Lift.Aligned.ordinary

/- Transfer of complex tests to real recoveries. -/
#check CutOverlaps.Lift.Comparison.gap
#check CutOverlaps.Lift.Comparison.restrict
#check CutOverlaps.Lift.Comparison.apart
#check CutOverlaps.Lift.Comparison.exponential
#check CutOverlaps.Lift.Comparison.distance
#check CutOverlaps.Lift.Comparison.linear
#check CutOverlaps.Lift.Comparison.remote_sample
#check CutOverlaps.Lift.Comparison.remote

/- Complex families at an arbitrary phase. -/
#check CutOverlaps.Components.Realized.holomorphic_tests

/- Exponential crowding of distinct products. -/
#check CutOverlaps.Products.row_mem
#check CutOverlaps.Products.read_entry
#check CutOverlaps.Products.small_rows
#check CutOverlaps.Products.many_products
#check CutOverlaps.Products.from_report
#check CutOverlaps.Products.at_rate
#check CutOverlaps.Products.crowded

/- Real neighborhoods with quantitative comparison. -/
#check CutOverlaps.Lift.smooth_near
#check CutOverlaps.Lift.real_enclosure
#check CutOverlaps.Lift.Comparison.from_tests
#check CutOverlaps.Lift.Enclosure.analytic
#check CutOverlaps.Lift.Enclosure.slope
#check CutOverlaps.Lift.Enclosure.compare
#check CutOverlaps.Lift.Enclosure.comparison

/- The real theorem with conditional first-return input. -/
#check CutOverlaps.Components.Realized.closing_bound
#check CutOverlaps.Components.Realized.enclosed_dimension
#check CutOverlaps.Components.Realized.real_dimension
#check CutOverlaps.Components.Realized.real_unit_dimension

/- Canonical reports for each positive real exponent. -/
#check CutOverlaps.Components.ExpReports.precision

/- Merging two terminal spellings. -/
#check CutOverlaps.PairReader.cases
#check CutOverlaps.PairReader.joined
#check CutOverlaps.PairReader.read_iff
#check CutOverlaps.PairReader.forget
#check CutOverlaps.PairReader.keeps
#check CutOverlaps.PairReader.alternatives
#check CutOverlaps.PairReader.merged_mass
#check CutOverlaps.PairReader.gain_pos
#check CutOverlaps.PairReader.score_bound
#check CutOverlaps.PairReader.uniform_cost

/- Recovering the spelling from one bit. -/
#check CutOverlaps.PairReader.tail_range
#check CutOverlaps.PairReader.undo
#check CutOverlaps.PairReader.determined
#check CutOverlaps.PairReader.diff
#check CutOverlaps.PairReader.saved
#check CutOverlaps.PairReader.increase

/- Projection entropy and the common fixed point. -/
#check CutOverlaps.Phase.Presentation.uniform_increase
#check CutOverlaps.Phase.Presentation.lower_from_increase
#check CutOverlaps.Phase.Presentation.projection_pos
#check CutOverlaps.Phase.Presentation.pinned
#check CutOverlaps.Phase.Presentation.projection_zero
#check CutOverlaps.Phase.Presentation.projection_pos_iff

/- A single point as an obstacle. -/
#check CutOverlaps.Phase.Presentation.avoid_point
#check CutOverlaps.Phase.Presentation.singleton_null
#check CutOverlaps.Phase.Presentation.no_atoms_iff

/- Arbitrary compact metric spaces. -/
#check CutOverlaps.Components.Shrinking.point_measurable
#check CutOverlaps.Components.Shrinking.criterion
#check CutOverlaps.Components.Shrinking.classification

/- Positive dimension and the original domain. -/
#check CutOverlaps.Components.Realized.moving_iff
#check CutOverlaps.Components.Realized.entropy_iff
#check CutOverlaps.Components.Realized.diffuse_iff
#check CutOverlaps.Components.Realized.intrinsic
#check CutOverlaps.Components.Realized.real_intrinsic
#check CutOverlaps.Components.Realized.unit_intrinsic
#check CutOverlaps.Components.Realized.plane_intrinsic

/- Small conditional balls from one-sided tests. -/
#check CutOverlaps.Signal.total
#check CutOverlaps.Signal.read_row
#check CutOverlaps.Signal.row_nonneg
#check CutOverlaps.Signal.split
#check CutOverlaps.Signal.gain
#check CutOverlaps.Signal.hit_payment
#check CutOverlaps.Signal.binary
#check CutOverlaps.Signal.event_cost
#check CutOverlaps.Signal.rare
#check CutOverlaps.Signal.light_stable
#check CutOverlaps.Signal.far_stable
#check CutOverlaps.Signal.mixture
#check CutOverlaps.Signal.light_price
#check CutOverlaps.Signal.band_mass

/- Spelling reports and greedy lists. -/
#check CutOverlaps.Signal.cover
#check CutOverlaps.Signal.center_spec
#check CutOverlaps.Signal.range_finite
#check CutOverlaps.Signal.records
#check CutOverlaps.Signal.recorded
#check CutOverlaps.Signal.Packing.tagged
#check CutOverlaps.Signal.Packing.between
#check CutOverlaps.Signal.Packing.precision
#check CutOverlaps.Signal.Packing.short
#check CutOverlaps.Signal.Packing.price
#check CutOverlaps.Signal.simple_count
#check CutOverlaps.Signal.step

/- Uniform use over all bands. -/
#check CutOverlaps.Signal.charge
#check CutOverlaps.Signal.fee_nonneg
#check CutOverlaps.Signal.fee_mono
#check CutOverlaps.Signal.Tests.weaken
#check CutOverlaps.Signal.Resolves.mono
#check CutOverlaps.Signal.iterate
#check CutOverlaps.Signal.back
#check CutOverlaps.Signal.down
#check CutOverlaps.Signal.descend

/- Conditionally independent site copies. -/
#check CutOverlaps.Signal.Copies.draw_prob
#check CutOverlaps.Signal.Copies.row_site
#check CutOverlaps.Signal.Copies.rectangle
#check CutOverlaps.Signal.Copies.origin
#check CutOverlaps.Signal.Copies.normalized
#check CutOverlaps.Signal.Copies.measurable_get
#check CutOverlaps.Signal.Copies.rectangle_row
#check CutOverlaps.Signal.Copies.one_row
#check CutOverlaps.Signal.Copies.coordinate
#check CutOverlaps.Signal.Copies.aligned
#check CutOverlaps.Signal.Copies.equivalent
#check CutOverlaps.Signal.Copies.marginal
#check CutOverlaps.Signal.Copies.single_info

/- Cost of repeated observations. -/
#check CutOverlaps.Signal.bundle
#check CutOverlaps.Signal.vector_read
#check CutOverlaps.Signal.vector_price

/- Tests on the product law. -/
#check CutOverlaps.Signal.Copies.mem_every
#check CutOverlaps.Signal.Copies.all_mass
#check CutOverlaps.Signal.Copies.single_mass
#check CutOverlaps.Signal.Copies.base_mass
#check CutOverlaps.Signal.Copies.readings
#check CutOverlaps.Signal.Copies.conditional_product
#check CutOverlaps.Signal.Copies.independent_cost
#check CutOverlaps.Signal.Copies.information
#check CutOverlaps.Signal.Copies.honest
#check CutOverlaps.Signal.Copies.missed
#check CutOverlaps.Signal.Copies.together
#check CutOverlaps.Signal.Copies.section_measurable
#check CutOverlaps.Signal.Copies.bands
#check CutOverlaps.Signal.Copies.base_lists
#check CutOverlaps.Signal.Copies.report

/- From fixed observations to all exponential precisions. -/
#check CutOverlaps.Signal.band_depth
#check CutOverlaps.Signal.linear_budget
#check CutOverlaps.Signal.scheduled
#check CutOverlaps.Signal.Protocol.budget
#check CutOverlaps.Signal.Protocol.canonical
#check CutOverlaps.Signal.Protocol.ordinary
#check CutOverlaps.Signal.cmi_mixture
#check CutOverlaps.Signal.truncate
#check CutOverlaps.Signal.cutoff
#check CutOverlaps.Signal.transfer
#check CutOverlaps.Signal.Source.protocol
#check CutOverlaps.Signal.Source.ordinary

/- Actual domains from the finite source protocol. -/
#check CutOverlaps.Components.Realized.signal_rate
#check CutOverlaps.Components.Realized.signal_real

/- Information balance at a cut. -/
#check CutOverlaps.Signal.balance
#check CutOverlaps.Signal.observation_bound
#check CutOverlaps.Signal.prefix_cost
#check CutOverlaps.Signal.continuation_cost
#check CutOverlaps.Signal.stationary_gain
#check CutOverlaps.Signal.reading

/- Gain at a fixed block size. -/
#check CutOverlaps.Chunk.monotone
#check CutOverlaps.Chunk.completed

/- High-mass grid lists. -/
#check CutOverlaps.Phase.Coding.small_grid
#check CutOverlaps.Phase.Coding.global_grid
#check CutOverlaps.Phase.Coding.local_price
#check CutOverlaps.Phase.Coding.sublinear

/- Integer grids and the information budget. -/
#check CutOverlaps.Signal.lower
#check CutOverlaps.Signal.upper
#check CutOverlaps.Signal.line
#check CutOverlaps.Signal.diverge
#check CutOverlaps.Signal.grid_slope
#check CutOverlaps.Signal.slope_error
#check CutOverlaps.Signal.error_at_length
#check CutOverlaps.Signal.short_exterior
#check CutOverlaps.Signal.fits

/- Endpoint information and an arbitrary extra flag. -/
#check CutOverlaps.Phase.Presentation.affine_gain
#check CutOverlaps.Phase.Presentation.image_error
#check CutOverlaps.Phase.Presentation.image_exact
#check CutOverlaps.Phase.Presentation.propagated
#check CutOverlaps.Phase.Presentation.forward_price
#check CutOverlaps.Phase.Presentation.near_tail
#check CutOverlaps.Phase.Presentation.inverse_price
#check CutOverlaps.Phase.Presentation.visible_longer
#check CutOverlaps.Phase.Presentation.fine_reading
#check CutOverlaps.Phase.Presentation.enhance
#check CutOverlaps.Phase.Presentation.approaching
#check CutOverlaps.Phase.Presentation.visible_price
#check CutOverlaps.Phase.Presentation.relative_source
#check CutOverlaps.Phase.Presentation.relative_ordinary

/- Two-anchor interpolation. -/
#check CutOverlaps.Anchor.chord
#check CutOverlaps.Anchor.amplification_nn
#check CutOverlaps.Anchor.curvature_nn
#check CutOverlaps.Anchor.chord_ratio
#check CutOverlaps.Anchor.suffix_remainder
#check CutOverlaps.Anchor.pair

/- Paying for nearby image locations. -/
#check CutOverlaps.Anchor.indexed
#check CutOverlaps.Anchor.emergency_good
#check CutOverlaps.Anchor.emergency_bad
#check CutOverlaps.Anchor.emergency_cost
#check CutOverlaps.Anchor.sample_index
#check CutOverlaps.Anchor.at_reading
#check CutOverlaps.Anchor.sample_value
#check CutOverlaps.Anchor.anchor_accuracy
#check CutOverlaps.Anchor.charge
#check CutOverlaps.Anchor.spelled
#check CutOverlaps.Anchor.bill
#check CutOverlaps.Anchor.tame_stable
#check CutOverlaps.Anchor.typical
#check CutOverlaps.Anchor.near
#check CutOverlaps.Anchor.nearby
#check CutOverlaps.Anchor.location_price

/- Choosing fixed slopes. -/
#check CutOverlaps.Anchor.decay_exponent
#check CutOverlaps.Anchor.absorb
#check CutOverlaps.Anchor.pay_mesh
#check CutOverlaps.Anchor.pay_inside
#check CutOverlaps.Anchor.pay_width
#check CutOverlaps.Anchor.rate_bound
#check CutOverlaps.Anchor.accurate
#check CutOverlaps.Anchor.choose
#check CutOverlaps.Anchor.funds
#check CutOverlaps.Anchor.suffix_size
#check CutOverlaps.Anchor.entropy_bound

/- Starting reports for genuine products. -/
#check CutOverlaps.Anchor.distinct
#check CutOverlaps.Anchor.start
#check CutOverlaps.Anchor.relative
#check CutOverlaps.Anchor.source
#check CutOverlaps.Anchor.ordinary

/- Consequences of the common suffix tests. -/
#check CutOverlaps.Components.Realized.from_sites
#check CutOverlaps.Components.Realized.sites_real
#check CutOverlaps.Components.Realized.sites_complex

/- Exceptionally small proposal derivatives. -/
#check CutOverlaps.Guarded.stable
#check CutOverlaps.Guarded.typical
#check CutOverlaps.Guarded.cheap
#check CutOverlaps.Guarded.stages
#check CutOverlaps.Guarded.relative
#check CutOverlaps.Guarded.source
#check CutOverlaps.Guarded.ordinary

/- Uniform absolute continuity under the independent cuts. -/
#check CutOverlaps.FamilyAC.mix
#check CutOverlaps.FamilyAC.conditioned

/- Uniform conditioning on a fixed cylinder. -/
#check CutOverlaps.Guarded.joint_ac
#check CutOverlaps.Guarded.experiments
#check CutOverlaps.Guarded.uniform_site

/- The exact probability law at a site. -/
#check CutOverlaps.Angles.Draw.sampled
#check CutOverlaps.Angles.Draw.row_mass
#check CutOverlaps.Angles.Draw.gate_mass
#check CutOverlaps.Angles.Draw.site_prob
#check CutOverlaps.Angles.Draw.site_same
#check CutOverlaps.Angles.Draw.site_price
#check CutOverlaps.Angles.Draw.true_site
#check CutOverlaps.Angles.Draw.false_site

/- Ordinary reports from geometric lists. -/
#check CutOverlaps.Guarded.read_visible
#check CutOverlaps.Guarded.tests
#check CutOverlaps.Guarded.plans_sites
#check CutOverlaps.Guarded.plan_ordinary

/- A small fraction of the spelling length. -/
#check CutOverlaps.Guarded.listing_budget
#check CutOverlaps.Guarded.scale_width
#check CutOverlaps.Guarded.fee
#check CutOverlaps.Guarded.dyadic_band
#check CutOverlaps.Guarded.thin_enough
#check CutOverlaps.Guarded.span
#check CutOverlaps.Guarded.scale_span

/- A witness and the scale at a single site. -/
#check CutOverlaps.Guarded.offset_le
#check CutOverlaps.Guarded.Witness.mono
#check CutOverlaps.Guarded.separated
#check CutOverlaps.Guarded.rescaled
#check CutOverlaps.Guarded.identity
#check CutOverlaps.Guarded.band

/- Actual angular lists from a Taylor window. -/
#check CutOverlaps.Guarded.at_witness
#check CutOverlaps.Guarded.list_at
#check CutOverlaps.Guarded.listed

/- A common choice of experiment for each length. -/
#check CutOverlaps.Guarded.slopes
#check CutOverlaps.Guarded.constants
#check CutOverlaps.Guarded.schedule
#check CutOverlaps.Guarded.plans
#check CutOverlaps.Guarded.calendar
#check CutOverlaps.Guarded.from_angles
#check CutOverlaps.Guarded.compressed

/- Dimension and rates with deterministic witness inputs. -/
#check CutOverlaps.Components.Realized.from_witnesses
#check CutOverlaps.Components.Realized.witness_real
#check CutOverlaps.Components.Realized.witness_complex

/- Divided differences on a shrinking image. -/
#check CutOverlaps.Interpolate.Tube.center
#check CutOverlaps.Interpolate.Tube.slope
#check CutOverlaps.Interpolate.Tube.difference
#check CutOverlaps.Interpolate.Frame.drop
#check CutOverlaps.Interpolate.Frame.slope
#check CutOverlaps.Interpolate.Control.mono
#check CutOverlaps.Interpolate.Tube.control
#check CutOverlaps.Interpolate.variation
#check CutOverlaps.Interpolate.lift
#check CutOverlaps.Interpolate.amount
#check CutOverlaps.Interpolate.uniform

/- Coded nodes and exact factorization. -/
#check CutOverlaps.Interpolate.nodes
#check CutOverlaps.Interpolate.scale
#check CutOverlaps.Interpolate.bounds
#check CutOverlaps.Interpolate.frames
#check CutOverlaps.Interpolate.tube
#check CutOverlaps.Interpolate.factor
#check CutOverlaps.Interpolate.offset
#check CutOverlaps.Interpolate.read

/- Uniform finite localization. -/
#check CutOverlaps.Interpolate.height_bound
#check CutOverlaps.Interpolate.located
#check CutOverlaps.Interpolate.peak
#check CutOverlaps.Interpolate.small
#check CutOverlaps.Interpolate.depth
#check CutOverlaps.Interpolate.locate
#check CutOverlaps.Interpolate.Located.near
#check CutOverlaps.Interpolate.Located.image
#check CutOverlaps.Interpolate.enter
#check CutOverlaps.Interpolate.test_value
#check CutOverlaps.Interpolate.witnesses

/- The Schwarz estimate on the whole compact core. -/
#check CutOverlaps.Components.RegularSystem.strict_derivative
#check CutOverlaps.Components.RegularSystem.distortion

/- From the finite angular experiment to ordinary reports. -/
#check CutOverlaps.Interpolate.source
#check CutOverlaps.Interpolate.ordinary

/- The real comparison domain. -/
#check CutOverlaps.Lift.Enclosure.ordinary
#check CutOverlaps.Lift.Enclosure.original

/- After the finite angular experiment. -/
#check CutOverlaps.Components.Realized.after_angles
#check CutOverlaps.Components.Realized.after_real_angles
#check CutOverlaps.Components.Realized.angular_dimension
#check CutOverlaps.Components.Realized.angular_interval
#check CutOverlaps.Components.Realized.plane_angular
#check CutOverlaps.Components.Realized.axis_angular
#check CutOverlaps.Components.Realized.real_angular
#check CutOverlaps.Components.Realized.real_unit_angular

/- Unrestricted testing at a single height. -/
#check CutOverlaps.Geometric.Probes.unrestricted
#check CutOverlaps.Geometric.ProbeSample.unrestricted
#check CutOverlaps.Geometric.ProbeLaw.unrestricted
#check CutOverlaps.Geometric.HeightGrowth.unrestricted
#check CutOverlaps.Geometric.HeightGrowth.equality

/- Polynomial growth on one disk. -/
#check CutOverlaps.Growth.degree
#check CutOverlaps.Growth.divide_mul
#check CutOverlaps.Growth.divide_value
#check CutOverlaps.Growth.divide_bound
#check CutOverlaps.Growth.polynomial
#check CutOverlaps.Growth.disk

/- Sizes of homogeneous substitutions. -/
#check CutOverlaps.Growth.substitute_degree
#check CutOverlaps.Growth.substitute_value
#check CutOverlaps.Growth.Fraction.compose
#check CutOverlaps.Growth.denominator
#check CutOverlaps.Growth.Quotients.letter
#check CutOverlaps.Growth.Quotients.common
#check CutOverlaps.Growth.word

/- Two-domain comparison. -/
#check CutOverlaps.Growth.Fraction.cross_degree
#check CutOverlaps.Growth.Fraction.weight_positive
#check CutOverlaps.Growth.Fraction.weight_ratio
#check CutOverlaps.Growth.Fraction.cross_size
#check CutOverlaps.Growth.Fraction.spread
#check CutOverlaps.Growth.comparison
#check CutOverlaps.Growth.index
#check CutOverlaps.Growth.logarithm
#check CutOverlaps.Growth.height_growth

/- Continuation of rational germs. -/
#check CutOverlaps.Growth.cancel
#check CutOverlaps.Growth.reduce
#check CutOverlaps.Growth.Quotients.reduced
#check CutOverlaps.Growth.Quotients.germs
#check CutOverlaps.Growth.extend
#check CutOverlaps.Growth.Quotients.mono
#check CutOverlaps.Growth.restrict
#check CutOverlaps.Growth.Germs.enclosure
#check CutOverlaps.Growth.new_standard
#check CutOverlaps.Growth.new_experiment
#check CutOverlaps.Growth.new_entropy
#check CutOverlaps.Growth.new_ratio
#check CutOverlaps.Growth.Germs.equality
#check CutOverlaps.Growth.Quotients.equality

/- Rational real traces. -/
#check CutOverlaps.Growth.RealQuotients.line
#check CutOverlaps.Growth.RealQuotients.germs

/- The real comparison using germs. -/
#check CutOverlaps.Lift.Enclosure.rational_equality

/- Dimension formulas for rational generators. -/
#check CutOverlaps.Components.Realized.rational_dimension
#check CutOverlaps.Components.Realized.plane_rational
#check CutOverlaps.Components.Realized.axis_rational
#check CutOverlaps.Components.Realized.enclosed_rational
#check CutOverlaps.Components.Realized.real_rational
#check CutOverlaps.Components.Realized.real_unit_rational

/- Missing one modulus on a circle. -/
#check CutOverlaps.Barrier.competitor
#check CutOverlaps.Barrier.alternatives
#check CutOverlaps.Barrier.collision
#check CutOverlaps.Barrier.Coefficients.compare
#check CutOverlaps.Barrier.Coefficients.pair
#check CutOverlaps.Barrier.repeated
#check CutOverlaps.Barrier.Coefficients.missed

/- Coefficient oscillation and avoiding projected roots. -/
#check CutOverlaps.Barrier.factors
#check CutOverlaps.Barrier.ratio
#check CutOverlaps.Barrier.member
#check CutOverlaps.Barrier.count
#check CutOverlaps.Barrier.spaced
#check CutOverlaps.Barrier.margin_pos
#check CutOverlaps.Barrier.avoid
#check CutOverlaps.Barrier.contact
#check CutOverlaps.Barrier.contour
#check CutOverlaps.Barrier.price_bound
#check CutOverlaps.Barrier.jump_bound
#check CutOverlaps.Barrier.coefficients

/- Propagation on disks and through a connected set. -/
#check CutOverlaps.Barrier.barrier
#check CutOverlaps.Barrier.Equation.grow
#check CutOverlaps.Barrier.Reach.more
#check CutOverlaps.Barrier.Reach.step
#check CutOverlaps.Barrier.connected
#check CutOverlaps.Barrier.uniform
#check CutOverlaps.Barrier.loss_power
#check CutOverlaps.Barrier.budget
#check CutOverlaps.Barrier.exterior
#check CutOverlaps.Barrier.Differences.growth
#check CutOverlaps.Barrier.Differences.equality

/- Three-variable polynomial elimination. -/
#check CutOverlaps.Elimination.triple_zero
#check CutOverlaps.Elimination.triple_one
#check CutOverlaps.Elimination.triple_two
#check CutOverlaps.Elimination.three
#check CutOverlaps.Elimination.volume
#check CutOverlaps.Elimination.inside
#check CutOverlaps.Elimination.multiplicity
#check CutOverlaps.Elimination.divides
#check CutOverlaps.Elimination.filled
#check CutOverlaps.Elimination.fit
#check CutOverlaps.Elimination.overlap
#check CutOverlaps.Elimination.count
#check CutOverlaps.Elimination.rank_bound
#check CutOverlaps.Elimination.kernel

/- Removal of common factors on an open set. -/
#check CutOverlaps.Elimination.below
#check CutOverlaps.Elimination.variable_free
#check CutOverlaps.Elimination.independent
#check CutOverlaps.Elimination.single
#check CutOverlaps.Elimination.continuous
#check CutOverlaps.Elimination.zero_of_shared
#check CutOverlaps.Elimination.remove
#check CutOverlaps.Elimination.project

/- The middle coordinate and algebraic composition. -/
#check CutOverlaps.Elimination.switch_ne
#check CutOverlaps.Elimination.switch_degree
#check CutOverlaps.Elimination.switch_zero
#check CutOverlaps.Elimination.switch_small
#check CutOverlaps.Elimination.last
#check CutOverlaps.Elimination.first_switch
#check CutOverlaps.Elimination.second_switch
#check CutOverlaps.Elimination.common
#check CutOverlaps.Elimination.Graph.more
#check CutOverlaps.Elimination.triple_cont
#check CutOverlaps.Elimination.Graph.compose

/- The shear, graph difference and coefficient layers. -/
#check CutOverlaps.Elimination.shear_shear
#check CutOverlaps.Elimination.shear_ne
#check CutOverlaps.Elimination.fixed
#check CutOverlaps.Elimination.shear_eval
#check CutOverlaps.Elimination.shear_shared
#check CutOverlaps.Elimination.linear
#check CutOverlaps.Elimination.shear_small
#check CutOverlaps.Elimination.Graph.difference
#check CutOverlaps.Elimination.layer_degree
#check CutOverlaps.Elimination.evaluate
#check CutOverlaps.Elimination.Graph.equation

/- Degree bounds and actual analytic branches. -/
#check CutOverlaps.Elimination.Letters.uniform
#check CutOverlaps.Elimination.identity
#check CutOverlaps.Elimination.word
#check CutOverlaps.Elimination.Letters.differences
#check CutOverlaps.Elimination.analytic
#check CutOverlaps.Elimination.Seed.extension
#check CutOverlaps.Elimination.Seed.equality
#check CutOverlaps.Elimination.Letters.equality
#check CutOverlaps.Elimination.RealLetters.line
#check CutOverlaps.Elimination.RealLetters.seed

/- The real interval through complex comparison. -/
#check CutOverlaps.Lift.Enclosure.algebraic_equality

/- Dimension formulas for algebraic generators. -/
#check CutOverlaps.Components.Realized.algebraic_dimension
#check CutOverlaps.Components.Realized.plane_algebraic
#check CutOverlaps.Components.Realized.axis_algebraic
#check CutOverlaps.Components.Realized.enclosed_algebraic
#check CutOverlaps.Components.Realized.real_algebraic
#check CutOverlaps.Components.Realized.real_unit_algebraic

/- One-sided charging and clipping. -/
#check CutOverlaps.Lags.uncharged
#check CutOverlaps.Lags.column
#check CutOverlaps.Lags.charged_bound
#check CutOverlaps.Lags.score_bound

/- Alignment of the future and clock multiplicity. -/
#check CutOverlaps.Lags.old
#check CutOverlaps.Lags.current
#check CutOverlaps.Lags.old_time
#check CutOverlaps.Lags.reading
#check CutOverlaps.Lags.reading_succ
#check CutOverlaps.Lags.travel
#check CutOverlaps.Lags.span
#check CutOverlaps.Lags.multiplicity

/- Integer levels with summable mass. -/
#check CutOverlaps.Lags.Profile.finite_cost
#check CutOverlaps.Lags.Profile.summable
#check CutOverlaps.Lags.Profile.cost_bounds
#check CutOverlaps.Lags.Profile.translated
#check CutOverlaps.Lags.Profile.product
#check CutOverlaps.Lags.Profile.fibers
#check CutOverlaps.Lags.Profile.packed
#check CutOverlaps.Lags.Profile.bound
#check CutOverlaps.Lags.Profile.simultaneous

/- Collision integrals and simultaneous coupling. -/
#check CutOverlaps.Lags.measurable_tick
#check CutOverlaps.Lags.Profile.measurable_pair
#check CutOverlaps.Lags.Profile.integrable_pair
#check CutOverlaps.Lags.Profile.measurable_debt
#check CutOverlaps.Lags.Profile.debt_bounds
#check CutOverlaps.Lags.preserved
#check CutOverlaps.Lags.Profile.cost_mean_bounds
#check CutOverlaps.Lags.Profile.remote

/- Comparison of clipped costs in a single row. -/
#check CutOverlaps.Lags.unit_transfer
#check CutOverlaps.Lags.clipped_transfer
#check CutOverlaps.Lags.Profile.integrable_debt
#check CutOverlaps.Lags.Profile.one_start
#check CutOverlaps.Lags.all_starts

/- A distribution on finite sets of starts. -/
#check CutOverlaps.Lags.split_at
#check CutOverlaps.Lags.all_off
#check CutOverlaps.Lags.separate
#check CutOverlaps.Lags.Schedule.one_pair
#check CutOverlaps.Lags.Schedule.off_mean
#check CutOverlaps.Lags.Schedule.mean
#check CutOverlaps.Lags.Profile.costs
#check CutOverlaps.Lags.Profile.mean
#check CutOverlaps.Lags.Profile.integrable_charge
#check CutOverlaps.Lags.Profile.mean_charge

/- Additional randomness and the uniform estimate. -/
#check CutOverlaps.Lags.Profile.row_measurable
#check CutOverlaps.Lags.Profile.score_measurable
#check CutOverlaps.Lags.Profile.score_bounds
#check CutOverlaps.Lags.Experiment.integrable_score
#check CutOverlaps.Lags.Experiment.bound
#check CutOverlaps.Lags.Schedule.upper
#check CutOverlaps.Lags.estimate
#check CutOverlaps.Lags.fees
#check CutOverlaps.Lags.sparse

/- Independent uniform offsets in the original sampling experiment. -/
#check CutOverlaps.Lags.Draws.total
#check CutOverlaps.Lags.Draws.changed
#check CutOverlaps.Lags.Draws.equal
#check CutOverlaps.Lags.Draws.marginal
#check CutOverlaps.Lags.Draws.slot_inj
#check CutOverlaps.Lags.Draws.ordered
#check CutOverlaps.Lags.Draws.decode
#check CutOverlaps.Lags.Draws.cardinal
#check CutOverlaps.Lags.Draws.subset
#check CutOverlaps.Lags.Draws.unique
#check CutOverlaps.Lags.Draws.sparse

/- Delayed observation at a uniform test index. -/
#check CutOverlaps.Lags.Batch.length_positive
#check CutOverlaps.Lags.Batch.size
#check CutOverlaps.Lags.Batch.nonneg
#check CutOverlaps.Lags.pace
#check CutOverlaps.Lags.quantitative
#check CutOverlaps.Lags.delay

/- Finite laws and independent sums from a common list. -/
#check CutOverlaps.Dictionary.Law.isProbability
#check CutOverlaps.Dictionary.encoded
#check CutOverlaps.Dictionary.choices
#check CutOverlaps.Dictionary.reconstruct
#check CutOverlaps.Dictionary.bound
#check CutOverlaps.Dictionary.independent

/- Geometric means using only the first mask. -/
#check CutOverlaps.Dictionary.Gauge.tail_nn
#check CutOverlaps.Dictionary.Gauge.outside
#check CutOverlaps.Dictionary.Gauge.inside
#check CutOverlaps.Dictionary.geometric
#check CutOverlaps.Dictionary.directed
#check CutOverlaps.Dictionary.Gauge.overlap_bound
#check CutOverlaps.Dictionary.Gauge.small

/- Parameter order and directed selection. -/
#check CutOverlaps.Dictionary.copies
#check CutOverlaps.Dictionary.Scale.choose
#check CutOverlaps.Dictionary.Scale.one
#check CutOverlaps.Dictionary.Scale.positive
#check CutOverlaps.Dictionary.Scale.eventual
#check CutOverlaps.Dictionary.greedy

/- Obstruction to a long list of separated laws. -/
#check CutOverlaps.Dictionary.Scale.budget
#check CutOverlaps.Dictionary.Scale.pairs
#check CutOverlaps.Dictionary.Scale.cost
#check CutOverlaps.Dictionary.Scale.hard
#check CutOverlaps.Dictionary.Scale.cover

/- One profile for all laws and all masks. -/
#check CutOverlaps.Dictionary.Scale.norm_one
#check CutOverlaps.Dictionary.Scale.norm_pos
#check CutOverlaps.Dictionary.Scale.total
#check CutOverlaps.Dictionary.Scale.captures
#check CutOverlaps.Dictionary.Scale.factor_pos
#check CutOverlaps.Dictionary.Scale.arithmetic
#check CutOverlaps.Dictionary.Scale.uniform
#check CutOverlaps.Dictionary.universal

/- A profile for each word and its application at the sampled positions. -/
#check CutOverlaps.Dictionary.Scale.words
#check CutOverlaps.Dictionary.Controls.shift
#check CutOverlaps.Dictionary.Controls.pathwise
#check CutOverlaps.Dictionary.Test.given
#check CutOverlaps.Dictionary.Test.average
#check CutOverlaps.Dictionary.rare

/- Ordered blocks of affine maps and the original sampling rule. -/
#check CutOverlaps.Dictionary.Affine.action
#check CutOverlaps.Dictionary.Affine.split
#check CutOverlaps.Dictionary.Affine.expansion
#check CutOverlaps.Dictionary.Affine.preceding
#check CutOverlaps.Dictionary.Affine.contribution
#check CutOverlaps.Dictionary.Affine.representation
#check CutOverlaps.Dictionary.Affine.fit
#check CutOverlaps.Dictionary.Affine.size
#check CutOverlaps.Dictionary.Affine.sparse_entropy

/- Shannon entropy of a finite law in coordinates. -/
#check CutOverlaps.Dictionary.Law.positive
#check CutOverlaps.Dictionary.Law.integrate
#check CutOverlaps.Dictionary.Law.one
#check CutOverlaps.Dictionary.Law.fiber_positive
#check CutOverlaps.Dictionary.Law.formula
#check CutOverlaps.Dictionary.Law.fiber_sum
#check CutOverlaps.Dictionary.Law.coins_single
#check CutOverlaps.Dictionary.Law.coins_one
#check CutOverlaps.Dictionary.Law.build_weight

/- Nonempty fibers and normalized conditional laws. -/
#check CutOverlaps.Dictionary.Split.mem
#check CutOverlaps.Dictionary.Split.represented
#check CutOverlaps.Dictionary.Split.at_mem
#check CutOverlaps.Dictionary.Split.at_tag
#check CutOverlaps.Dictionary.Split.at_value
#check CutOverlaps.Dictionary.Split.at_sum
#check CutOverlaps.Dictionary.Split.partition
#check CutOverlaps.Dictionary.Split.pos
#check CutOverlaps.Dictionary.Split.total
#check CutOverlaps.Dictionary.Split.fraction_pos
#check CutOverlaps.Dictionary.Split.fraction_sum
#check CutOverlaps.Dictionary.Split.share
#check CutOverlaps.Dictionary.Split.inside
#check CutOverlaps.Dictionary.Split.average

/- Entropy after a finite label. -/
#check CutOverlaps.Dictionary.Split.atom
#check CutOverlaps.Dictionary.Split.atom_price
#check CutOverlaps.Dictionary.Split.conditional_price
#check CutOverlaps.Dictionary.Split.reveal
#check CutOverlaps.Dictionary.Split.by_tag
#check CutOverlaps.Dictionary.Split.code

/- Conditional means and distance comparison. -/
#check CutOverlaps.Dictionary.Cell.nn
#check CutOverlaps.Dictionary.Cell.positive
#check CutOverlaps.Dictionary.Cell.same
#check CutOverlaps.Dictionary.Cell.reversible
#check CutOverlaps.Dictionary.Cell.tower
#check CutOverlaps.Dictionary.Cell.compare
#check CutOverlaps.Dictionary.Cell.constant
#check CutOverlaps.Dictionary.Cell.add
#check CutOverlaps.Dictionary.Cell.fixed
#check CutOverlaps.Dictionary.Cell.anchor
#check CutOverlaps.Dictionary.Cell.local_bound

/- Refinement by arbitrary labels and arbitrary translated grids. -/
#check CutOverlaps.Dictionary.Cell.refinement
#check CutOverlaps.Dictionary.Cell.refined
#check CutOverlaps.Dictionary.Grids.valid
#check CutOverlaps.Dictionary.Grids.level
#check CutOverlaps.Dictionary.Gauge.tail_limit
#check CutOverlaps.Dictionary.Grids.tail

/- Before conditioning on the ordered factors. -/
#check CutOverlaps.Dictionary.Scale.panel
#check CutOverlaps.Dictionary.Supported.fiber
#check CutOverlaps.Dictionary.Panel.labeled
#check CutOverlaps.Dictionary.Panel.priced
#check CutOverlaps.Dictionary.mixtures

/- Stationary code for the ordered factors. -/
#check CutOverlaps.Dictionary.Affine.read_factor
#check CutOverlaps.Dictionary.Affine.readings
#check CutOverlaps.Dictionary.Affine.refine
#check CutOverlaps.Dictionary.Affine.record_cost
#check CutOverlaps.Dictionary.Affine.bill_mean
#check CutOverlaps.Dictionary.Affine.bill_integrable
#check CutOverlaps.Dictionary.Affine.code_positive
#check CutOverlaps.Dictionary.Affine.kraft
#check CutOverlaps.Dictionary.Affine.code_supported
#check CutOverlaps.Dictionary.Affine.supports

/- Actual posterior word laws. -/
#check CutOverlaps.Dictionary.Law.group
#check CutOverlaps.Dictionary.Posterior.measurable
#check CutOverlaps.Dictionary.Posterior.single
#check CutOverlaps.Dictionary.Posterior.test

/- Price of one sample before revealing its factors. -/
#check CutOverlaps.Dictionary.Affine.bounded
#check CutOverlaps.Dictionary.Affine.prior
#check CutOverlaps.Dictionary.Affine.seen_measurable
#check CutOverlaps.Dictionary.Affine.move
#check CutOverlaps.Dictionary.Affine.at_bill
#check CutOverlaps.Dictionary.Affine.Query.quoted
#check CutOverlaps.Dictionary.Affine.actual
#check CutOverlaps.Dictionary.Affine.Query.captured

/- Averaging over sampled positions. -/
#check CutOverlaps.Dictionary.Affine.Query.pointwise
#check CutOverlaps.Dictionary.Affine.Query.given
#check CutOverlaps.Dictionary.Affine.budget
#check CutOverlaps.Dictionary.Affine.Query.total
#check CutOverlaps.Dictionary.Affine.posterior_bound

/- Unscaled and scaled linear products. -/
#check CutOverlaps.Dictionary.Similarity.action
#check CutOverlaps.Dictionary.Similarity.tally_depends
#check CutOverlaps.Dictionary.Similarity.scalars
#check CutOverlaps.Dictionary.Similarity.counts_at
#check CutOverlaps.Dictionary.Similarity.determine
#check CutOverlaps.Dictionary.Similarity.recover
#check CutOverlaps.Dictionary.Similarity.price
#check CutOverlaps.Dictionary.Similarity.negligible
#check CutOverlaps.Dictionary.Similarity.comparison
#check CutOverlaps.Dictionary.Similarity.rate_le
#check CutOverlaps.Dictionary.Similarity.rate_eq

/- Frequent sparse resolutions and the linear entropy rate. -/
#check CutOverlaps.Dictionary.Affine.entropy_nonnegative
#check CutOverlaps.Dictionary.Affine.choose_block
#check CutOverlaps.Dictionary.Affine.normalized
#check CutOverlaps.Dictionary.Affine.upper
#check CutOverlaps.Dictionary.Affine.endpoint

/- Similarity application with stated resolution input. -/
#check CutOverlaps.Dictionary.Similarity.duration
#check CutOverlaps.Dictionary.Similarity.charged
#check CutOverlaps.Dictionary.Similarity.from_resolution

/- Nested grids and mass released at a child. -/
#check CutOverlaps.Dictionary.Cell.bounded
#check CutOverlaps.Dictionary.Cell.unit
#check CutOverlaps.Dictionary.Cell.live
#check CutOverlaps.Dictionary.Cell.shrink
#check CutOverlaps.Dictionary.Cell.price_drop
#check CutOverlaps.Dictionary.Cell.peel_one
#check CutOverlaps.Dictionary.Cell.peel
#check CutOverlaps.Dictionary.Cell.nonneg
#check CutOverlaps.Dictionary.Cell.cancel
#check CutOverlaps.Dictionary.Cell.paid
#check CutOverlaps.Dictionary.Cell.upper

/- Pointwise path accounting and observed entropy. -/
#check CutOverlaps.Dictionary.Dyadic.positive
#check CutOverlaps.Dictionary.Dyadic.single
#check CutOverlaps.Dictionary.Dyadic.step
#check CutOverlaps.Dictionary.Dyadic.path
#check CutOverlaps.Dictionary.Dyadic.isolate
#check CutOverlaps.Dictionary.Dyadic.vanish
#check CutOverlaps.Dictionary.Dyadic.pointwise
#check CutOverlaps.Dictionary.Dyadic.mean
#check CutOverlaps.Dictionary.Dyadic.nonnegative
#check CutOverlaps.Dictionary.Dyadic.bound
#check CutOverlaps.Dictionary.Dyadic.total

/- Extension to the integer clock and finite grid families. -/
#check CutOverlaps.Dictionary.Dyadic.nonnegative_scale
#check CutOverlaps.Dictionary.Dyadic.express
#check CutOverlaps.Dictionary.Dyadic.read_nn
#check CutOverlaps.Dictionary.Dyadic.read_le
#check CutOverlaps.Dictionary.Dyadic.sum_read
#check CutOverlaps.Dictionary.Dyadic.width_nn
#check CutOverlaps.Dictionary.Dyadic.nn_dispersion
#check CutOverlaps.Dictionary.Dyadic.uniform
#check CutOverlaps.Dictionary.Dyadic.budget
#check CutOverlaps.Dictionary.Dyadic.summable

/- Grid estimates and Euclidean similarities. -/
#check CutOverlaps.Dictionary.Dyadic.Loss.gauge
#check CutOverlaps.Dictionary.Dyadic.Loss.grids
#check CutOverlaps.Dictionary.Dyadic.Chart.label
#check CutOverlaps.Dictionary.Dyadic.Chart.ordinary_bound
#check CutOverlaps.Dictionary.Dyadic.Chart.ordinary_budget
#check CutOverlaps.Dictionary.Dyadic.height
#check CutOverlaps.Dictionary.Dyadic.entropy
#check CutOverlaps.Dictionary.Similarity.ordinary

/- Binary event costs and geometric means. -/
#check CutOverlaps.Dictionary.Narrow.Bill.empty
#check CutOverlaps.Dictionary.Narrow.Bill.plus
#check CutOverlaps.Dictionary.Narrow.Bill.times
#check CutOverlaps.Dictionary.Narrow.Bill.family
#check CutOverlaps.Dictionary.Narrow.Bill.mass
#check CutOverlaps.Dictionary.Narrow.Bill.joint
#check CutOverlaps.Dictionary.Narrow.Bill.root
#check CutOverlaps.Dictionary.Narrow.Bill.reading

/- Conditional chain rule at a node. -/
#check CutOverlaps.Dictionary.Narrow.restrict
#check CutOverlaps.Dictionary.Narrow.cheap
#check CutOverlaps.Dictionary.Narrow.split
#check CutOverlaps.Dictionary.Narrow.join
#check CutOverlaps.Dictionary.Narrow.thin.mono
#check CutOverlaps.Dictionary.Narrow.fits.mono
#check CutOverlaps.Dictionary.Narrow.free

/- Adaptive cuts on successively smaller boxes. -/
#check CutOverlaps.Dictionary.Narrow.trim
#check CutOverlaps.Dictionary.Narrow.halve
#check CutOverlaps.Dictionary.Narrow.steps
#check CutOverlaps.Dictionary.Narrow.round_part
#check CutOverlaps.Dictionary.Narrow.full
#check CutOverlaps.Dictionary.Narrow.levels
#check CutOverlaps.Dictionary.Narrow.next_size
#check CutOverlaps.Dictionary.Narrow.start_size
#check CutOverlaps.Dictionary.Narrow.refine_all
#check CutOverlaps.Dictionary.Narrow.midpoint
#check CutOverlaps.Dictionary.Narrow.initial
#check CutOverlaps.Dictionary.Narrow.account
#check CutOverlaps.Dictionary.Narrow.settled
#check CutOverlaps.Dictionary.Narrow.distinguishes
#check CutOverlaps.Dictionary.Narrow.adaptive

/- Fixed physical shifts and an original-law anchor. -/
#check CutOverlaps.Dictionary.Narrow.residue
#check CutOverlaps.Dictionary.Narrow.gap
#check CutOverlaps.Dictionary.Narrow.endpoint
#check CutOverlaps.Dictionary.Narrow.choice
#check CutOverlaps.Dictionary.Narrow.common
#check CutOverlaps.Dictionary.Narrow.vector
#check CutOverlaps.Dictionary.Narrow.reserve
#check CutOverlaps.Dictionary.Narrow.reserve_nn
#check CutOverlaps.Dictionary.Narrow.cover
#check CutOverlaps.Dictionary.Narrow.anchor
#check CutOverlaps.Dictionary.Narrow.reserve_average

/- Bounds for the two-draw dispersion on any branch. -/
#check CutOverlaps.Dictionary.Narrow.spread
#check CutOverlaps.Dictionary.Narrow.spread_nn
#check CutOverlaps.Dictionary.Narrow.compare
#check CutOverlaps.Dictionary.Narrow.allocation
#check CutOverlaps.Dictionary.Narrow.allocate
#check CutOverlaps.Dictionary.Narrow.allocation_total

/- Pair charges and the root budget. -/
#check CutOverlaps.Dictionary.Narrow.pairs
#check CutOverlaps.Dictionary.Narrow.half
#check CutOverlaps.Dictionary.Narrow.half_nn
#check CutOverlaps.Dictionary.Narrow.pairs_at
#check CutOverlaps.Dictionary.Narrow.row
#check CutOverlaps.Dictionary.Narrow.root_sum
#check CutOverlaps.Dictionary.Narrow.charge
#check CutOverlaps.Dictionary.Narrow.geometric_pair
#check CutOverlaps.Dictionary.Narrow.scale_cost
#check CutOverlaps.Dictionary.Narrow.from_threshold
#check CutOverlaps.Dictionary.Narrow.overlap_finite
#check CutOverlaps.Dictionary.Narrow.root_cost

/- Independent product inputs and event restrictions. -/
#check CutOverlaps.Dictionary.Narrow.copies
#check CutOverlaps.Dictionary.Narrow.replace
#check CutOverlaps.Dictionary.Narrow.recover
#check CutOverlaps.Dictionary.Narrow.exchange
#check CutOverlaps.Dictionary.Narrow.atom
#check CutOverlaps.Dictionary.Narrow.preserve
#check CutOverlaps.Dictionary.Narrow.weight
#check CutOverlaps.Dictionary.Narrow.restricted
#check CutOverlaps.Dictionary.Narrow.two
#check CutOverlaps.Dictionary.Narrow.rectangle
#check CutOverlaps.Dictionary.Narrow.internal
#check CutOverlaps.Dictionary.Narrow.apart
#check CutOverlaps.Dictionary.Narrow.double
#check CutOverlaps.Dictionary.Narrow.factor
#check CutOverlaps.Dictionary.Narrow.Scalar
#check CutOverlaps.Dictionary.Narrow.cost

/- Actual scalar tests and sum readings. -/
#check CutOverlaps.Dictionary.Narrow.component
#check CutOverlaps.Dictionary.Narrow.coordinate
#check CutOverlaps.Dictionary.Narrow.rest
#check CutOverlaps.Dictionary.Narrow.tuple
#check CutOverlaps.Dictionary.Narrow.read
#check CutOverlaps.Dictionary.Narrow.stable
#check CutOverlaps.Dictionary.Narrow.independent
#check CutOverlaps.Dictionary.Narrow.total_read
#check CutOverlaps.Dictionary.Narrow.reads
#check CutOverlaps.Dictionary.Narrow.unit
#check CutOverlaps.Dictionary.Narrow.spread_le
#check CutOverlaps.Dictionary.Narrow.spread_add
#check CutOverlaps.Dictionary.Narrow.coordinate_le
#check CutOverlaps.Dictionary.Narrow.accountAt
#check CutOverlaps.Dictionary.Narrow.account_total
#check CutOverlaps.Dictionary.Narrow.one_cost
#check CutOverlaps.Dictionary.Narrow.rest_cost

/- Prices for independent sums of Euclidean vectors. -/
#check CutOverlaps.Dictionary.Narrow.fee
#check CutOverlaps.Dictionary.Narrow.local_tests
#check CutOverlaps.Dictionary.Narrow.budget
#check CutOverlaps.Dictionary.Narrow.cumulative
#check CutOverlaps.Dictionary.Narrow.tuple_mass
#check CutOverlaps.Dictionary.Narrow.tuple_bits
#check CutOverlaps.Dictionary.Narrow.member_entropy
#check CutOverlaps.Dictionary.Narrow.table_entropy
#check CutOverlaps.Dictionary.Narrow.adding
#check CutOverlaps.Dictionary.Narrow.correlations_nonnegative
#check CutOverlaps.Dictionary.Narrow.uniform
#check CutOverlaps.Dictionary.Narrow.loss

/- Scalar threshold application. -/
#check CutOverlaps.Dictionary.Similarity.threshold

/- Binary cost with complementary square-root odds. -/
#check CutOverlaps.Dictionary.Odds.log_one
#check CutOverlaps.Dictionary.Odds.one_side
#check CutOverlaps.Dictionary.Odds.row
#check CutOverlaps.Dictionary.Odds.root
#check CutOverlaps.Dictionary.Odds.reciprocal
#check CutOverlaps.Dictionary.Odds.basic
#check CutOverlaps.Dictionary.Odds.price
#check CutOverlaps.Dictionary.Odds.two_pieces
#check CutOverlaps.Dictionary.Odds.one_row
#check CutOverlaps.Dictionary.Odds.totals
#check CutOverlaps.Dictionary.Odds.quote
#check CutOverlaps.Dictionary.Odds.payment

/- Scalar forecast on the sum cell. -/
#check CutOverlaps.Dictionary.Odds.before
#check CutOverlaps.Dictionary.Odds.cdf
#check CutOverlaps.Dictionary.Odds.cdf_yes
#check CutOverlaps.Dictionary.Odds.cdf_nn
#check CutOverlaps.Dictionary.Odds.cdf_le
#check CutOverlaps.Dictionary.Odds.complement
#check CutOverlaps.Dictionary.Odds.forecast
#check CutOverlaps.Dictionary.Odds.bound
#check CutOverlaps.Dictionary.Odds.profile
#check CutOverlaps.Dictionary.Odds.flow
#check CutOverlaps.Dictionary.Odds.profile_nn
#check CutOverlaps.Dictionary.Odds.flow_nn
#check CutOverlaps.Dictionary.Odds.moves

/- Quantiles with atoms and the upper tail. -/
#check CutOverlaps.Dictionary.Odds.increment
#check CutOverlaps.Dictionary.Odds.quantile
#check CutOverlaps.Dictionary.Odds.compare_root
#check CutOverlaps.Dictionary.Odds.deficit
#check CutOverlaps.Dictionary.Odds.major
#check CutOverlaps.Dictionary.Odds.minor
#check CutOverlaps.Dictionary.Odds.estimate
#check CutOverlaps.Dictionary.Odds.sum_rule
#check CutOverlaps.Dictionary.Odds.sum_rule_one
#check CutOverlaps.Dictionary.Odds.weight_nn
#check CutOverlaps.Dictionary.Odds.event
#check CutOverlaps.Dictionary.Odds.cdf_expr
#check CutOverlaps.Dictionary.Odds.eligible

/- Areas and one-sided profile estimates. -/
#check CutOverlaps.Dictionary.Odds.mark
#check CutOverlaps.Dictionary.Odds.mark_nn
#check CutOverlaps.Dictionary.Odds.mark_i
#check CutOverlaps.Dictionary.Odds.area
#check CutOverlaps.Dictionary.Odds.tail
#check CutOverlaps.Dictionary.Odds.tail_nn
#check CutOverlaps.Dictionary.Odds.ray_i
#check CutOverlaps.Dictionary.Odds.tail_i
#check CutOverlaps.Dictionary.Odds.area_sum
#check CutOverlaps.Dictionary.Odds.gap_eq
#check CutOverlaps.Dictionary.Odds.total_tail
#check CutOverlaps.Dictionary.Odds.deficit_eq
#check CutOverlaps.Dictionary.Odds.neg_invariant
#check CutOverlaps.Dictionary.Odds.one
#check CutOverlaps.Dictionary.Odds.cost
#check CutOverlaps.Dictionary.Odds.cost_nn
#check CutOverlaps.Dictionary.Odds.pair_bound
#check CutOverlaps.Dictionary.Odds.quadratic

/- Integration and choice of a scalar cut. -/
#check CutOverlaps.Dictionary.Odds.measurable
#check CutOverlaps.Dictionary.Odds.flow_i
#check CutOverlaps.Dictionary.Odds.cost_i
#check CutOverlaps.Dictionary.Odds.polynomial
#check CutOverlaps.Dictionary.Odds.integrated
#check CutOverlaps.Dictionary.Odds.flip_left
#check CutOverlaps.Dictionary.Odds.flip_right
#check CutOverlaps.Dictionary.Odds.summand
#check CutOverlaps.Dictionary.Odds.bill
#check CutOverlaps.Dictionary.Odds.atom_i
#check CutOverlaps.Dictionary.Odds.atom_area
#check CutOverlaps.Dictionary.Odds.total
#check CutOverlaps.Dictionary.Odds.testCost
#check CutOverlaps.Dictionary.Odds.amount
#check CutOverlaps.Dictionary.Odds.point
#check CutOverlaps.Dictionary.Odds.measurable_cost
#check CutOverlaps.Dictionary.Odds.integrated_threshold
#check CutOverlaps.Dictionary.Odds.window
#check CutOverlaps.Dictionary.Odds.scalar

/- Euclidean independent sums without extra input. -/
#check CutOverlaps.Dictionary.Odds.uniform
#check CutOverlaps.Dictionary.Odds.loss
#check CutOverlaps.Dictionary.Odds.adding

/- Euclidean application of sparse resolution. -/
#check CutOverlaps.Dictionary.Similarity.euclidean

/- Geometric columns and an asymmetric expansion. -/
#check CutOverlaps.Dictionary.Transfer.ratio
#check CutOverlaps.Dictionary.Transfer.cap
#check CutOverlaps.Dictionary.Transfer.positive
#check CutOverlaps.Dictionary.Transfer.diagonal
#check CutOverlaps.Dictionary.Transfer.next
#check CutOverlaps.Dictionary.Transfer.product
#check CutOverlaps.Dictionary.Transfer.cap_nn
#check CutOverlaps.Dictionary.Transfer.row
#check CutOverlaps.Dictionary.Transfer.bill
#check CutOverlaps.Dictionary.Transfer.cap_sum
#check CutOverlaps.Dictionary.Transfer.expand
#check CutOverlaps.Dictionary.Transfer.expand_card
#check CutOverlaps.Dictionary.Transfer.remote
#check CutOverlaps.Dictionary.Transfer.cheap
#check CutOverlaps.Dictionary.Transfer.total
#check CutOverlaps.Dictionary.Transfer.column
#check CutOverlaps.Dictionary.Transfer.charge

/- Terminal recovery by telescoped jumps. -/
#check CutOverlaps.Dictionary.Transfer.jump
#check CutOverlaps.Dictionary.Transfer.energy
#check CutOverlaps.Dictionary.Transfer.error
#check CutOverlaps.Dictionary.Transfer.step
#check CutOverlaps.Dictionary.Transfer.first
#check CutOverlaps.Dictionary.Transfer.path_length
#check CutOverlaps.Dictionary.Transfer.path
#check CutOverlaps.Dictionary.Transfer.pair_distance
#check CutOverlaps.Dictionary.Transfer.settle
#check CutOverlaps.Dictionary.Transfer.reserve
#check CutOverlaps.Dictionary.Transfer.reserve_nn
#check CutOverlaps.Dictionary.Transfer.reserve_mono
#check CutOverlaps.Dictionary.Transfer.absorb
#check CutOverlaps.Dictionary.Transfer.summed

/- A common absolute grid cell at the last small scale. -/
#check CutOverlaps.Dictionary.Transfer.last
#check CutOverlaps.Dictionary.Transfer.together
#check CutOverlaps.Dictionary.Transfer.Readers.track
#check CutOverlaps.Dictionary.Transfer.Readers.motion
#check CutOverlaps.Dictionary.Transfer.Readers.nn
#check CutOverlaps.Dictionary.Transfer.Readers.dominates
#check CutOverlaps.Dictionary.Transfer.Readers.pair

/- Similarity and the fixed near-terminal width. -/
#check CutOverlaps.Dictionary.Transfer.extent
#check CutOverlaps.Dictionary.Transfer.extent_nn
#check CutOverlaps.Dictionary.Transfer.enough
#check CutOverlaps.Dictionary.Transfer.width
#check CutOverlaps.Dictionary.Transfer.room
#check CutOverlaps.Dictionary.Transfer.Board.lower
#check CutOverlaps.Dictionary.Transfer.Board.upper
#check CutOverlaps.Dictionary.Transfer.Board.motion
#check CutOverlaps.Dictionary.Transfer.Board.chargeAt
#check CutOverlaps.Dictionary.Transfer.Board.motion_nn
#check CutOverlaps.Dictionary.Transfer.Board.charge_nn
#check CutOverlaps.Dictionary.Transfer.Board.early
#check CutOverlaps.Dictionary.Transfer.Board.close
#check CutOverlaps.Dictionary.Transfer.Board.at_grid

/- True posterior and the integer-clock mask. -/
#check CutOverlaps.Dictionary.Transfer.average_mul
#check CutOverlaps.Dictionary.Transfer.scatter
#check CutOverlaps.Dictionary.Transfer.Board.factor
#check CutOverlaps.Dictionary.Transfer.Board.level
#check CutOverlaps.Dictionary.Transfer.Board.collect
#check CutOverlaps.Dictionary.Transfer.Board.point
#check CutOverlaps.Dictionary.Transfer.Board.pointwise
#check CutOverlaps.Dictionary.Transfer.Board.bill
#check CutOverlaps.Dictionary.Transfer.Board.partial_sum
#check CutOverlaps.Dictionary.Transfer.absolute
#check CutOverlaps.Dictionary.Transfer.size
#check CutOverlaps.Dictionary.Transfer.Board.integer
#check CutOverlaps.Dictionary.Transfer.Board.posterior

/- Exponential change of law. -/
#check CutOverlaps.Dictionary.Predict.tilted
#check CutOverlaps.Dictionary.Predict.cost
#check CutOverlaps.Dictionary.Predict.covers
#check CutOverlaps.Dictionary.Predict.integral
#check CutOverlaps.Dictionary.Predict.unit
#check CutOverlaps.Dictionary.Predict.relative
#check CutOverlaps.Dictionary.Predict.scaled
#check CutOverlaps.Dictionary.Predict.same
#check CutOverlaps.Dictionary.Predict.nonnegative

/- Predictable charges in finite cells. -/
#check CutOverlaps.Dictionary.Predict.slope
#check CutOverlaps.Dictionary.Predict.slope_nn
#check CutOverlaps.Dictionary.Predict.chord
#check CutOverlaps.Dictionary.Predict.line
#check CutOverlaps.Dictionary.Predict.mean
#check CutOverlaps.Dictionary.Predict.mean_mul
#check CutOverlaps.Dictionary.Predict.mean_nn
#check CutOverlaps.Dictionary.Predict.one
#check CutOverlaps.Dictionary.Predict.free
#check CutOverlaps.Dictionary.Predict.section_mgf
#check CutOverlaps.Dictionary.Predict.row
#check CutOverlaps.Dictionary.Predict.paid
#check CutOverlaps.Dictionary.Predict.carry
#check CutOverlaps.Dictionary.Predict.next
#check CutOverlaps.Dictionary.Predict.Rows
#check CutOverlaps.Dictionary.Predict.Rows.decision
#check CutOverlaps.Dictionary.Predict.Rows.history
#check CutOverlaps.Dictionary.Predict.Rows.step
#check CutOverlaps.Dictionary.Predict.Rows.iterate
#check CutOverlaps.Dictionary.Predict.Rows.transfer

/- Product spelling laws with exact marginal charges. -/
#check CutOverlaps.Dictionary.Predict.factor_on
#check CutOverlaps.Dictionary.Predict.localRead
#check CutOverlaps.Dictionary.Predict.product_free
#check CutOverlaps.Dictionary.Predict.support
#check CutOverlaps.Dictionary.Predict.information
#check CutOverlaps.Dictionary.Predict.raw
#check CutOverlaps.Dictionary.Predict.marginals
#check CutOverlaps.Dictionary.Predict.one_coordinate
#check CutOverlaps.Dictionary.Predict.excess
#check CutOverlaps.Dictionary.Predict.Boxes
#check CutOverlaps.Dictionary.Predict.Boxes.rows
#check CutOverlaps.Dictionary.Predict.Boxes.bound

/- Barycentres and averaging in nested cells. -/
#check CutOverlaps.Dictionary.Cell.fraction
#check CutOverlaps.Dictionary.Cell.fractions
#check CutOverlaps.Dictionary.Cell.nonnegative
#check CutOverlaps.Dictionary.Cell.weights
#check CutOverlaps.Dictionary.Cell.square
#check CutOverlaps.Dictionary.Cell.center
#check CutOverlaps.Dictionary.Cell.fixed_center
#check CutOverlaps.Dictionary.Cell.read
#check CutOverlaps.Dictionary.Cell.reading
#check CutOverlaps.Dictionary.Cell.distance
#check CutOverlaps.Dictionary.Cell.distance_square
#check CutOverlaps.Dictionary.Cell.restriction
#check CutOverlaps.Dictionary.Cell.condition
#check CutOverlaps.Dictionary.Cell.shrink_to

/- Grid cost net of the initial multiplier. -/
#check CutOverlaps.Dictionary.Dyadic.net
#check CutOverlaps.Dictionary.Dyadic.labelled

/- Reference labels and displacements. -/
#check CutOverlaps.Dictionary.Reference.label
#check CutOverlaps.Dictionary.Reference.price
#check CutOverlaps.Dictionary.Reference.point
#check CutOverlaps.Dictionary.Reference.path
#check CutOverlaps.Dictionary.Reference.motion
#check CutOverlaps.Dictionary.Reference.loss
#check CutOverlaps.Dictionary.Reference.finer
#check CutOverlaps.Dictionary.Reference.small
#check CutOverlaps.Dictionary.Reference.known
#check CutOverlaps.Dictionary.Reference.nonnegative
#check CutOverlaps.Dictionary.Reference.priced
#check CutOverlaps.Dictionary.Reference.budget
#check CutOverlaps.Dictionary.Reference.from_parent
#check CutOverlaps.Dictionary.Reference.ceiling
#check CutOverlaps.Dictionary.Reference.pointwise
#check CutOverlaps.Dictionary.Reference.linear
#check CutOverlaps.Dictionary.Reference.energy
#check CutOverlaps.Dictionary.Reference.spelling

/- Covariance trace and terminal recovery. -/
#check CutOverlaps.Dictionary.Reference.variance
#check CutOverlaps.Dictionary.Reference.constant
#check CutOverlaps.Dictionary.Reference.bound
#check CutOverlaps.Dictionary.Reference.inside
#check CutOverlaps.Dictionary.Reference.conditional
#check CutOverlaps.Dictionary.Reference.grid
#check CutOverlaps.Dictionary.Reference.reader
#check CutOverlaps.Dictionary.Reference.actual
#check CutOverlaps.Dictionary.Reference.account
#check CutOverlaps.Dictionary.Reference.dimension
#check CutOverlaps.Dictionary.Reference.allowance
#check CutOverlaps.Dictionary.Reference.resolved
#check CutOverlaps.Dictionary.Reference.eventually_resolved
#check CutOverlaps.Dictionary.Reference.recover

/- One conditional law in a product history. -/
#check CutOverlaps.Dictionary.Rectangle.mixed
#check CutOverlaps.Dictionary.Rectangle.value
#check CutOverlaps.Dictionary.Rectangle.slab
#check CutOverlaps.Dictionary.Rectangle.box
#check CutOverlaps.Dictionary.Rectangle.inside
#check CutOverlaps.Dictionary.Rectangle.shape
#check CutOverlaps.Dictionary.Rectangle.swap
#check CutOverlaps.Dictionary.Rectangle.product_mass
#check CutOverlaps.Dictionary.Rectangle.crossing
#check CutOverlaps.Dictionary.Rectangle.single
#check CutOverlaps.Dictionary.Rectangle.one
#check CutOverlaps.Dictionary.Rectangle.live
#check CutOverlaps.Dictionary.Rectangle.average
#check CutOverlaps.Dictionary.Rectangle.by_value

/- A clock driven by the ordered list of multipliers. -/
#check CutOverlaps.Dictionary.Frames.marks
#check CutOverlaps.Dictionary.Frames.field
#check CutOverlaps.Dictionary.Frames.key
#check CutOverlaps.Dictionary.Frames.test
#check CutOverlaps.Dictionary.Frames.history
#check CutOverlaps.Dictionary.Frames.active
#check CutOverlaps.Dictionary.Frames.change
#check CutOverlaps.Dictionary.Frames.rate
#check CutOverlaps.Dictionary.Frames.gate
#check CutOverlaps.Dictionary.Frames.same
#check CutOverlaps.Dictionary.Frames.fixed
#check CutOverlaps.Dictionary.Frames.shape
#check CutOverlaps.Dictionary.Frames.label_eq
#check CutOverlaps.Dictionary.Frames.previous
#check CutOverlaps.Dictionary.Frames.earlier
#check CutOverlaps.Dictionary.Frames.rate_eq
#check CutOverlaps.Dictionary.Frames.gate_eq
#check CutOverlaps.Dictionary.Frames.change_eq
#check CutOverlaps.Dictionary.Frames.visible

/- Actual predictable selection and global entropy cost. -/
#check CutOverlaps.Dictionary.Frames.bounds
#check CutOverlaps.Dictionary.Frames.observed
#check CutOverlaps.Dictionary.Frames.mean
#check CutOverlaps.Dictionary.Frames.boxes
#check CutOverlaps.Dictionary.Frames.separate
#check CutOverlaps.Dictionary.Frames.excess
#check CutOverlaps.Dictionary.Frames.amount
#check CutOverlaps.Dictionary.Frames.gated
#check CutOverlaps.Dictionary.Frames.ungated

/- Combining shifts in the true law. -/
#check CutOverlaps.Dictionary.Frames.expensive
#check CutOverlaps.Dictionary.Frames.all
#check CutOverlaps.Dictionary.Frames.levels
#check CutOverlaps.Dictionary.Frames.cheap
#check CutOverlaps.Dictionary.Frames.total
#check CutOverlaps.Dictionary.Frames.all_nn
#check CutOverlaps.Dictionary.Frames.cheap_nn
#check CutOverlaps.Dictionary.Frames.total_nn
#check CutOverlaps.Dictionary.Frames.clock
#check CutOverlaps.Dictionary.Frames.exposure
#check CutOverlaps.Dictionary.Frames.column
#check CutOverlaps.Dictionary.Frames.charges
#check CutOverlaps.Dictionary.Frames.unrestricted
#check CutOverlaps.Dictionary.Frames.shifts
#check CutOverlaps.Dictionary.Frames.cheap_price
#check CutOverlaps.Dictionary.Frames.total_price

/- Finite conditional samples in the actual probability space. -/
#check CutOverlaps.Dictionary.Kernel.support
#check CutOverlaps.Dictionary.Kernel.point
#check CutOverlaps.Dictionary.Kernel.positive
#check CutOverlaps.Dictionary.Kernel.member
#check CutOverlaps.Dictionary.Kernel.sum
#check CutOverlaps.Dictionary.Kernel.share
#check CutOverlaps.Dictionary.Kernel.full
#check CutOverlaps.Dictionary.Kernel.unit
#check CutOverlaps.Dictionary.Kernel.sample
#check CutOverlaps.Dictionary.Kernel.supported
#check CutOverlaps.Dictionary.Kernel.mean
#check CutOverlaps.Dictionary.Kernel.space
#check CutOverlaps.Dictionary.Kernel.reads
#check CutOverlaps.Dictionary.Kernel.measurable
#check CutOverlaps.Dictionary.Kernel.cell
#check CutOverlaps.Dictionary.Kernel.sub
#check CutOverlaps.Dictionary.Kernel.on_cell
#check CutOverlaps.Dictionary.Kernel.conditional
#check CutOverlaps.Dictionary.Kernel.expectation

/- The conditional law and its entropy as a posterior. -/
#check CutOverlaps.Dictionary.Kernel.push
#check CutOverlaps.Dictionary.Kernel.draw
#check CutOverlaps.Dictionary.Kernel.atom
#check CutOverlaps.Dictionary.Kernel.posterior
#check CutOverlaps.Dictionary.Kernel.live
#check CutOverlaps.Dictionary.Kernel.support_ae
#check CutOverlaps.Dictionary.Kernel.mass
#check CutOverlaps.Dictionary.Kernel.row
#check CutOverlaps.Dictionary.Kernel.expected

/- The common multiplier list and one terminal label. -/
#check CutOverlaps.Dictionary.Frames.common
#check CutOverlaps.Dictionary.Frames.terminal
#check CutOverlaps.Dictionary.Frames.data
#check CutOverlaps.Dictionary.Frames.ready
#check CutOverlaps.Dictionary.Frames.marks_eq
#check CutOverlaps.Dictionary.Frames.expensive_eq
#check CutOverlaps.Dictionary.Frames.terminal_eq
#check CutOverlaps.Dictionary.Frames.marked
#check CutOverlaps.Dictionary.Frames.small

/- Actual conditional relative observations. -/
#check CutOverlaps.Dictionary.View.index
#check CutOverlaps.Dictionary.View.mask
#check CutOverlaps.Dictionary.View.value
#check CutOverlaps.Dictionary.View.draw
#check CutOverlaps.Dictionary.View.tail
#check CutOverlaps.Dictionary.View.visible
#check CutOverlaps.Dictionary.View.posterior
#check CutOverlaps.Dictionary.View.reward
#check CutOverlaps.Dictionary.View.absolute
#check CutOverlaps.Dictionary.View.common_cell
#check CutOverlaps.Dictionary.View.single_recovery
#check CutOverlaps.Dictionary.View.separation
#check CutOverlaps.Dictionary.View.board
#check CutOverlaps.Dictionary.View.motion
#check CutOverlaps.Dictionary.View.paid
#check CutOverlaps.Dictionary.View.sampled
#check CutOverlaps.Dictionary.View.expected

/- The sum over tests of the individual charges. -/
#check CutOverlaps.Dictionary.Frames.bill
#check CutOverlaps.Dictionary.Frames.reserve
#check CutOverlaps.Dictionary.Frames.test_bill
#check CutOverlaps.Dictionary.Frames.expected_bill

/- Uniform finite resolution for every chosen test set. -/
#check CutOverlaps.Dictionary.View.transfer
#check CutOverlaps.Dictionary.View.information

/- Pricing the common observation once. -/
#check CutOverlaps.Dictionary.Shared.chain
#check CutOverlaps.Dictionary.Shared.known
#check CutOverlaps.Dictionary.Shared.monotone
#check CutOverlaps.Dictionary.Shared.pair
#check CutOverlaps.Dictionary.Shared.gather
#check CutOverlaps.Dictionary.Shared.sum
#check CutOverlaps.Dictionary.Shared.joint
#check CutOverlaps.Dictionary.Shared.signal
#check CutOverlaps.Dictionary.Shared.index
#check CutOverlaps.Dictionary.Shared.marginal
#check CutOverlaps.Dictionary.Shared.together
#check CutOverlaps.Dictionary.Shared.all
#check CutOverlaps.Dictionary.Shared.selected

/- A sparse observation of the exceptional levels. -/
#check CutOverlaps.Dictionary.Shared.binary
#check CutOverlaps.Dictionary.Shared.priced
#check CutOverlaps.Dictionary.Shared.flags
#check CutOverlaps.Dictionary.Shared.count
#check CutOverlaps.Dictionary.Shared.sparse_price

/- Expected data costs. -/
#check CutOverlaps.Dictionary.Frames.endCost
#check CutOverlaps.Dictionary.Frames.count
#check CutOverlaps.Dictionary.Frames.remembers
#check CutOverlaps.Dictionary.Frames.common_price
#check CutOverlaps.Dictionary.Frames.enlarged
#check CutOverlaps.Dictionary.Frames.budget

/- Simultaneous estimates on actual posteriors. -/
#check CutOverlaps.Dictionary.View.one
#check CutOverlaps.Dictionary.View.read
#check CutOverlaps.Dictionary.View.retain
#check CutOverlaps.Dictionary.View.resolution

/- Pulling a finite posterior back to an infinite path. -/
#check CutOverlaps.Dictionary.Kernel.transfer
#check CutOverlaps.Dictionary.Kernel.transfer_on
#check CutOverlaps.Dictionary.Kernel.integrable
#check CutOverlaps.Dictionary.Kernel.pull_conditional
#check CutOverlaps.Dictionary.Kernel.pull_posterior

/- Observed spelling tuples at a fixed choice of starts. -/
#check CutOverlaps.Dictionary.Survey.tests
#check CutOverlaps.Dictionary.Survey.size
#check CutOverlaps.Dictionary.Survey.mask
#check CutOverlaps.Dictionary.Survey.measurable
#check CutOverlaps.Dictionary.Survey.finite
#check CutOverlaps.Dictionary.Survey.wordLaw
#check CutOverlaps.Dictionary.Survey.posterior
#check CutOverlaps.Dictionary.Survey.image
#check CutOverlaps.Dictionary.Survey.images
#check CutOverlaps.Dictionary.Survey.valid
#check CutOverlaps.Dictionary.Survey.information
#check CutOverlaps.Dictionary.Survey.dispersion

/- Pathwise charges at the sampled starts. -/
#check CutOverlaps.Dictionary.Survey.room
#check CutOverlaps.Dictionary.Survey.ready
#check CutOverlaps.Dictionary.Survey.count
#check CutOverlaps.Dictionary.Survey.sizeBound
#check CutOverlaps.Dictionary.Survey.tailBound
#check CutOverlaps.Dictionary.Survey.lowerBound
#check CutOverlaps.Dictionary.Survey.cash
#check CutOverlaps.Dictionary.Survey.outside
#check CutOverlaps.Dictionary.Survey.cash_ok
#check CutOverlaps.Dictionary.Survey.outside_ok
#check CutOverlaps.Dictionary.Survey.amount
#check CutOverlaps.Dictionary.Survey.tail
#check CutOverlaps.Dictionary.Survey.gain

/- The actual schedule experiment. -/
#check CutOverlaps.Dictionary.Series.experiment
#check CutOverlaps.Dictionary.Series.query
#check CutOverlaps.Dictionary.Series.sizeBound
#check CutOverlaps.Dictionary.Series.tailBound
#check CutOverlaps.Dictionary.Series.lowerBound
#check CutOverlaps.Dictionary.Series.size
#check CutOverlaps.Dictionary.Series.lost
#check CutOverlaps.Dictionary.Series.reward

/- Expectations over the offsets. -/
#check CutOverlaps.Dictionary.Average.mean
#check CutOverlaps.Dictionary.Average.constant
#check CutOverlaps.Dictionary.Average.add
#check CutOverlaps.Dictionary.Average.sub
#check CutOverlaps.Dictionary.Average.left
#check CutOverlaps.Dictionary.Average.right

/- Normalised scalar estimates. -/
#check CutOverlaps.Dictionary.Series.count
#check CutOverlaps.Dictionary.Series.separate
#check CutOverlaps.Dictionary.Series.excess
#check CutOverlaps.Dictionary.Series.multipliers
#check CutOverlaps.Dictionary.Series.margin
#check CutOverlaps.Dictionary.Series.size_formula
#check CutOverlaps.Dictionary.Series.lower_formula
#check CutOverlaps.Dictionary.Series.widthFactor
#check CutOverlaps.Dictionary.Series.packets
#check CutOverlaps.Dictionary.Series.tail_formula
#check CutOverlaps.Dictionary.Series.volume
#check CutOverlaps.Dictionary.Series.Bounds
#check CutOverlaps.Dictionary.Series.monotone
#check CutOverlaps.Dictionary.Series.homogeneous
#check CutOverlaps.Dictionary.Series.high
#check CutOverlaps.Dictionary.Series.total

/- Choosing parameters at a fixed target tolerance. -/
#check CutOverlaps.Dictionary.Series.error
#check CutOverlaps.Dictionary.Series.packets_zero
#check CutOverlaps.Dictionary.Series.signal_zero
#check CutOverlaps.Dictionary.Series.choose
#check CutOverlaps.Dictionary.Series.Bounds.mask
#check CutOverlaps.Dictionary.Series.Bounds.tail
#check CutOverlaps.Dictionary.Series.Bounds.earn

/- The sparse hypothesis and the rate endpoint. -/
#check CutOverlaps.Dictionary.Sparse
#check CutOverlaps.Dictionary.Sparse.frequent
#check CutOverlaps.Dictionary.Similarity.from_sparse

/- A prescribed partition of the prefix. -/
#check CutOverlaps.Dictionary.Layout.inj
#check CutOverlaps.Dictionary.Layout.begins
#check CutOverlaps.Dictionary.Layout.total
#check CutOverlaps.Dictionary.Layout.inside
#check CutOverlaps.Dictionary.Layout.part
#check CutOverlaps.Dictionary.Layout.join
#check CutOverlaps.Dictionary.Layout.complete

/- The three segments in every superblock. -/
#check CutOverlaps.Dictionary.Divide.digit
#check CutOverlaps.Dictionary.Divide.cut
#check CutOverlaps.Dictionary.Divide.first
#check CutOverlaps.Dictionary.Divide.second
#check CutOverlaps.Dictionary.Divide.third
#check CutOverlaps.Dictionary.Divide.step
#check CutOverlaps.Dictionary.Divide.selectTest
#check CutOverlaps.Dictionary.Divide.atStart
#check CutOverlaps.Dictionary.Divide.layout

/- Enumerating the stationary spelling law. -/
#check CutOverlaps.Dictionary.Spell.names
#check CutOverlaps.Dictionary.Spell.index
#check CutOverlaps.Dictionary.Spell.measurable
#check CutOverlaps.Dictionary.Spell.law
#check CutOverlaps.Dictionary.Spell.read
#check CutOverlaps.Dictionary.Spell.same
#check CutOverlaps.Dictionary.Spell.price

/- The exact finite experiment and its entropy. -/
#check CutOverlaps.Dictionary.Layout.laws
#check CutOverlaps.Dictionary.Layout.read
#check CutOverlaps.Dictionary.Layout.measurable
#check CutOverlaps.Dictionary.Layout.joint
#check CutOverlaps.Dictionary.Layout.source
#check CutOverlaps.Dictionary.Layout.marginal
#check CutOverlaps.Dictionary.Layout.value
#check CutOverlaps.Dictionary.Layout.tested_value
#check CutOverlaps.Dictionary.Layout.exactRead
#check CutOverlaps.Dictionary.Layout.separate
#check CutOverlaps.Dictionary.Layout.cost
#check CutOverlaps.Dictionary.Layout.price_sum
#check CutOverlaps.Dictionary.Layout.rate
#check CutOverlaps.Dictionary.Layout.uniform

/- Multipliers with an explicit contraction ratio. -/
#check CutOverlaps.Dictionary.RatioMark.ext
#check CutOverlaps.Dictionary.RatioMark.level
#check CutOverlaps.Dictionary.RatioMark.rounded
#check CutOverlaps.Dictionary.RatioMark.level_eq
#check CutOverlaps.Dictionary.RatioMark.linear
#check CutOverlaps.Dictionary.RatioMark.timeOf
#check CutOverlaps.Dictionary.RatioMark.act_word
#check CutOverlaps.Dictionary.RatioMark.ratio_word
#check CutOverlaps.Dictionary.RatioMark.cost_word
#check CutOverlaps.Dictionary.RatioMark.stamp
#check CutOverlaps.Dictionary.RatioMark.positive
#check CutOverlaps.Dictionary.RatioMark.maps

/- The finite survey supplied by the layout. -/
#check CutOverlaps.Dictionary.Layout.before
#check CutOverlaps.Dictionary.Layout.before_succ
#check CutOverlaps.Dictionary.Layout.mark
#check CutOverlaps.Dictionary.Layout.relative
#check CutOverlaps.Dictionary.Layout.frames
#check CutOverlaps.Dictionary.Layout.view
#check CutOverlaps.Dictionary.Layout.shift_read
#check CutOverlaps.Dictionary.Layout.part_eq
#check CutOverlaps.Dictionary.Layout.translate
#check CutOverlaps.Dictionary.Layout.marked
#check CutOverlaps.Dictionary.Layout.formed
#check CutOverlaps.Dictionary.Layout.clock
#check CutOverlaps.Dictionary.Layout.normalized
#check CutOverlaps.Dictionary.Layout.unit
#check CutOverlaps.Dictionary.Layout.survey

/- Time and separation of the finite tests. -/
#check CutOverlaps.Dictionary.Layout.tags
#check CutOverlaps.Dictionary.Layout.elapsed
#check CutOverlaps.Dictionary.Layout.bump
#check CutOverlaps.Dictionary.Layout.interval
#check CutOverlaps.Dictionary.Layout.gap
#check CutOverlaps.Dictionary.Layout.mesh
#check CutOverlaps.Dictionary.Layout.carry

/- Uniform linear bounds on the clock. -/
#check CutOverlaps.Dictionary.ClockRange.make
#check CutOverlaps.Dictionary.ClockRange.horizon
#check CutOverlaps.Dictionary.ClockRange.long
#check CutOverlaps.Dictionary.ClockRange.eventually_long
#check CutOverlaps.Dictionary.ClockRange.upper_bound

/- The final level resolves every test. -/
#check CutOverlaps.Dictionary.Layout.room
#check CutOverlaps.Dictionary.Layout.enough
#check CutOverlaps.Dictionary.Layout.clock_room
#check CutOverlaps.Dictionary.Layout.ready

/- Rotation labels and exact multiplier entropy. -/
#check CutOverlaps.Dictionary.RatioMark.rate_le
#check CutOverlaps.Dictionary.RatioMark.rate_maps
#check CutOverlaps.Dictionary.RatioMark.cheap

/- The joint marker bill and translation entropy. -/
#check CutOverlaps.Dictionary.Layout.factor
#check CutOverlaps.Dictionary.Layout.price_factor
#check CutOverlaps.Dictionary.Layout.table
#check CutOverlaps.Dictionary.Layout.action
#check CutOverlaps.Dictionary.Layout.price_action
#check CutOverlaps.Dictionary.Layout.recover
#check CutOverlaps.Dictionary.Layout.price_relative

/- Fixed volume estimates. -/
#check CutOverlaps.Dictionary.Series.translations
#check CutOverlaps.Dictionary.Series.terminals
#check CutOverlaps.Dictionary.Series.difference
#check CutOverlaps.Dictionary.Series.earned
#check CutOverlaps.Dictionary.Series.spent

/- Natural word and terminal grid estimates. -/
#check CutOverlaps.Dictionary.Natural.grid
#check CutOverlaps.Dictionary.Natural.label
#check CutOverlaps.Dictionary.Natural.neighbor
#check CutOverlaps.Dictionary.Natural.options
#check CutOverlaps.Dictionary.Natural.fee
#check CutOverlaps.Dictionary.Natural.cells
#check CutOverlaps.Dictionary.Natural.lists
#check CutOverlaps.Dictionary.Natural.bound
#check CutOverlaps.Dictionary.Natural.depth
#check CutOverlaps.Dictionary.Natural.localCell
#check CutOverlaps.Dictionary.Natural.width
#check CutOverlaps.Dictionary.Natural.lower
#check CutOverlaps.Dictionary.Natural.scale
#check CutOverlaps.Dictionary.Natural.close
#check CutOverlaps.Dictionary.Natural.reading
#check CutOverlaps.Dictionary.Natural.depends
#check CutOverlaps.Dictionary.Natural.word
#check CutOverlaps.Dictionary.Natural.word_at
#check CutOverlaps.Dictionary.Natural.charge

/- The absolute price of a single terminal cell. -/
#check CutOverlaps.Dictionary.Layout.natural
#check CutOverlaps.Dictionary.Layout.endLevel
#check CutOverlaps.Dictionary.Layout.location
#check CutOverlaps.Dictionary.Layout.covered
#check CutOverlaps.Dictionary.Layout.terminal_fee
#check CutOverlaps.Dictionary.Layout.natural_price
#check CutOverlaps.Dictionary.Layout.single_end

/- Construction of the series. -/
#check CutOverlaps.Dictionary.Layout
#check CutOverlaps.Dictionary.RatioMark
#check CutOverlaps.Dictionary.ClockRange
#check CutOverlaps.Dictionary.canonical
#check CutOverlaps.Dictionary.price_read
#check CutOverlaps.Dictionary.Average.le
#check CutOverlaps.Dictionary.Average.ge

/- The source terms at finite scale. -/
#check CutOverlaps.Dictionary.actualRate
#check CutOverlaps.Dictionary.Accurate
#check CutOverlaps.Dictionary.accurate
#check CutOverlaps.Dictionary.Accurate.relative
#check CutOverlaps.Dictionary.capacity
#check CutOverlaps.Dictionary.full_length
#check CutOverlaps.Dictionary.volume_one
#check CutOverlaps.Dictionary.cap
#check CutOverlaps.Dictionary.Accurate.costs

/- The two remaining scalar bounds. -/
#check CutOverlaps.Dictionary.absoluteCount
#check CutOverlaps.Dictionary.AbsoluteRare
#check CutOverlaps.Dictionary.Natural.estimate
#check CutOverlaps.Dictionary.Natural.estimate.with_fee
#check CutOverlaps.Dictionary.Accurate.bounds
#check CutOverlaps.Dictionary.AbsoluteRare.sparse
#check CutOverlaps.Dictionary.Similarity.absolute

/- The clock of an actual affine word. -/
#check CutOverlaps.Dictionary.Natural.L
#check CutOverlaps.Dictionary.Natural.B
#check CutOverlaps.Dictionary.Natural.floor
#check CutOverlaps.Dictionary.Natural.ratio
#check CutOverlaps.Dictionary.Natural.duration
#check CutOverlaps.Dictionary.Natural.level_bound
#check CutOverlaps.Dictionary.Natural.grows
#check CutOverlaps.Dictionary.Natural.shrinks

/- The canonical measurable coding. -/
#check CutOverlaps.Dictionary.Natural.fits
#check CutOverlaps.Dictionary.Natural.converges
#check CutOverlaps.Dictionary.Natural.code
#check CutOverlaps.Dictionary.Natural.tends
#check CutOverlaps.Dictionary.Natural.error
#check CutOverlaps.Dictionary.Natural.same_translation
#check CutOverlaps.Dictionary.Natural.measurable

/- Tubes at variable levels and their overlap. -/
#check CutOverlaps.Dictionary.Natural.tube
#check CutOverlaps.Dictionary.Natural.enlarge
#check CutOverlaps.Dictionary.Natural.compared
#check CutOverlaps.Dictionary.Natural.cellsNear
#check CutOverlaps.Dictionary.Natural.nearby
#check CutOverlaps.Dictionary.Natural.multiplicity
#check CutOverlaps.Dictionary.Natural.subexponential
#check CutOverlaps.Dictionary.Natural.tube_sum
#check CutOverlaps.Dictionary.Natural.tube_price

/- The output law and its support. -/
#check CutOverlaps.Dictionary.Natural.image
#check CutOverlaps.Dictionary.Natural.cylinder
#check CutOverlaps.Dictionary.Natural.mass

/- The exact pointwise slope of the natural observation. -/
#check CutOverlaps.Dictionary.Natural.chi
#check CutOverlaps.Dictionary.Natural.time_limit
#check CutOverlaps.Dictionary.Natural.clock_limit
#check CutOverlaps.Dictionary.Natural.radius
#check CutOverlaps.Dictionary.Natural.ballMass
#check CutOverlaps.Dictionary.Natural.radius_limit
#check CutOverlaps.Dictionary.Natural.radial_price
#check CutOverlaps.Dictionary.Natural.near
#check CutOverlaps.Dictionary.Natural.surprise
#check CutOverlaps.Dictionary.Natural.live
#check CutOverlaps.Dictionary.Natural.outer
#check CutOverlaps.Dictionary.Natural.inner
#check CutOverlaps.Dictionary.Natural.point_limit

/- The expected slope of word information. -/
#check CutOverlaps.Dictionary.Natural.lower_mean
#check CutOverlaps.Dictionary.Natural.mean_limit
#check CutOverlaps.Dictionary.Natural.scores
#check CutOverlaps.Dictionary.Natural.normal
#check CutOverlaps.Dictionary.Natural.below
#check CutOverlaps.Dictionary.Natural.mean_equation
#check CutOverlaps.Dictionary.Natural.estimate_of_exact

/- The unconditional lower inequality. -/
#check CutOverlaps.Dictionary.Natural.observe
#check CutOverlaps.Dictionary.Natural.lower_rate

/- The rate equality from the sparse absolute count. -/
#check CutOverlaps.Dictionary.Similarity.equality

/- The finite characteristic function and positive kernel. -/
#check CutOverlaps.Dictionary.Packet.wave
#check CutOverlaps.Dictionary.Packet.unit
#check CutOverlaps.Dictionary.Packet.wave_sub
#check CutOverlaps.Dictionary.Packet.wave_sum
#check CutOverlaps.Dictionary.Packet.square_re
#check CutOverlaps.Dictionary.Packet.cos_drop
#check CutOverlaps.Dictionary.Packet.char
#check CutOverlaps.Dictionary.Packet.char_sq
#check CutOverlaps.Dictionary.Packet.second
#check CutOverlaps.Dictionary.Packet.two_second
#check CutOverlaps.Dictionary.Packet.char_bound
#check CutOverlaps.Dictionary.Packet.heat
#check CutOverlaps.Dictionary.Packet.heat_neg
#check CutOverlaps.Dictionary.Packet.heat_one
#check CutOverlaps.Dictionary.Packet.tail
#check CutOverlaps.Dictionary.Packet.heat_step
#check CutOverlaps.Dictionary.Packet.sum_heat_edge
#check CutOverlaps.Dictionary.Packet.heat_split
#check CutOverlaps.Dictionary.Packet.row_bound
#check CutOverlaps.Dictionary.Packet.gaussian
#check CutOverlaps.Dictionary.Packet.gaussian_bound
#check CutOverlaps.Dictionary.Packet.Cube
#check CutOverlaps.Dictionary.Packet.freq
#check CutOverlaps.Dictionary.Packet.arg
#check CutOverlaps.Dictionary.Packet.kernel
#check CutOverlaps.Dictionary.Packet.kernel_product
#check CutOverlaps.Dictionary.Packet.band
#check CutOverlaps.Dictionary.Packet.thick
#check CutOverlaps.Dictionary.Packet.kernel_expand

/- Tensorisation and atom bounds on the product sample. -/
#check CutOverlaps.Dictionary.Packet.Terms
#check CutOverlaps.Dictionary.Packet.packetSum
#check CutOverlaps.Dictionary.Packet.projected
#check CutOverlaps.Dictionary.Packet.centred
#check CutOverlaps.Dictionary.Packet.small
#check CutOverlaps.Dictionary.Packet.diagonal
#check CutOverlaps.Dictionary.Packet.atoms
#check CutOverlaps.Dictionary.Packet.spread
#check CutOverlaps.Dictionary.Packet.factor
#check CutOverlaps.Dictionary.Packet.char_product
#check CutOverlaps.Dictionary.Packet.translated
#check CutOverlaps.Dictionary.Packet.product_gaussian
#check CutOverlaps.Dictionary.Packet.upper_kernel
#check CutOverlaps.Dictionary.Packet.bins
#check CutOverlaps.Dictionary.Packet.upper
#check CutOverlaps.Dictionary.Packet.mesh
#check CutOverlaps.Dictionary.Packet.narrow
#check CutOverlaps.Dictionary.Packet.cubeMass
#check CutOverlaps.Dictionary.Packet.lower_kernel
#check CutOverlaps.Dictionary.Packet.mass_bound
#check CutOverlaps.Dictionary.Packet.full
#check CutOverlaps.Dictionary.Packet.span
#check CutOverlaps.Dictionary.Packet.gain
#check CutOverlaps.Dictionary.Packet.gain_le
#check CutOverlaps.Dictionary.Packet.entropy_lower

/- A finite code for integer observations. -/
#check CutOverlaps.Dictionary.Packet.density
#check CutOverlaps.Dictionary.Packet.pool
#check CutOverlaps.Dictionary.Packet.subcode
#check CutOverlaps.Dictionary.Packet.tariff
#check CutOverlaps.Dictionary.Packet.tariff_step
#check CutOverlaps.Dictionary.Packet.tariff_sum
#check CutOverlaps.Dictionary.Packet.integer_sum
#check CutOverlaps.Dictionary.Packet.lengthCode
#check CutOverlaps.Dictionary.Packet.length_positive
#check CutOverlaps.Dictionary.Packet.length_sum
#check CutOverlaps.Dictionary.Packet.length_bits
#check CutOverlaps.Dictionary.Packet.first_bound
#check CutOverlaps.Dictionary.Packet.round_abs
#check CutOverlaps.Dictionary.Packet.integer_price
#check CutOverlaps.Dictionary.Packet.scalar_price

/- Transverse entropy and projection gain. -/
#check CutOverlaps.Dictionary.Packet.eval_integral
#check CutOverlaps.Dictionary.Packet.orthogonal
#check CutOverlaps.Dictionary.Packet.sum_squares
#check CutOverlaps.Dictionary.Packet.projected_second
#check CutOverlaps.Dictionary.Packet.axis_second
#check CutOverlaps.Dictionary.Packet.shade
#check CutOverlaps.Dictionary.Packet.visible
#check CutOverlaps.Dictionary.Packet.transverse
#check CutOverlaps.Dictionary.Packet.dimLoss
#check CutOverlaps.Dictionary.Packet.line_gain

/- Independent addition and exact carry counts. -/
#check CutOverlaps.Dictionary.Packet.wiring
#check CutOverlaps.Dictionary.Packet.binary_price
#check CutOverlaps.Dictionary.Packet.independent_labels
#check CutOverlaps.Dictionary.Packet.fst_price
#check CutOverlaps.Dictionary.Packet.snd_price
#check CutOverlaps.Dictionary.Packet.carry
#check CutOverlaps.Dictionary.Packet.floor_add
#check CutOverlaps.Dictionary.Packet.flags
#check CutOverlaps.Dictionary.Packet.total_mesh
#check CutOverlaps.Dictionary.Packet.full_mesh
#check CutOverlaps.Dictionary.Packet.transverse_mesh
#check CutOverlaps.Dictionary.Packet.carries
#check CutOverlaps.Dictionary.Packet.grid_sum
#check CutOverlaps.Dictionary.Packet.arrayLoss
#check CutOverlaps.Dictionary.Packet.packet_add

/- Covariance and orthogonal diagonalisation. -/
#check CutOverlaps.Dictionary.Packet.zeroMean
#check CutOverlaps.Dictionary.Packet.energy
#check CutOverlaps.Dictionary.Packet.short
#check CutOverlaps.Dictionary.Packet.covariance
#check CutOverlaps.Dictionary.Packet.symmetric
#check CutOverlaps.Dictionary.Packet.quadratic
#check CutOverlaps.Dictionary.Packet.aligned
#check CutOverlaps.Dictionary.Packet.spectral
#check CutOverlaps.Dictionary.Packet.arr
#check CutOverlaps.Dictionary.Packet.read_arg
#check CutOverlaps.Dictionary.Packet.centred_arr
#check CutOverlaps.Dictionary.Packet.form
#check CutOverlaps.Dictionary.Packet.component
#check CutOverlaps.Dictionary.Packet.eigen_nonneg
#check CutOverlaps.Dictionary.Packet.eigen_sum
#check CutOverlaps.Dictionary.Packet.diagonal_arr
#check CutOverlaps.Dictionary.Packet.same_dim
#check CutOverlaps.Dictionary.Packet.frequency_norm
#check CutOverlaps.Dictionary.Packet.short_arr
#check CutOverlaps.Dictionary.Packet.sum_arr
#check CutOverlaps.Dictionary.Packet.coordinate_upper
#check CutOverlaps.Dictionary.Packet.largest_lower

/- Frames and the choice of any leading unit vector. -/
#check CutOverlaps.Dictionary.Packet.logSide
#check CutOverlaps.Dictionary.Packet.lower_span
#check CutOverlaps.Dictionary.Packet.widthCost
#check CutOverlaps.Dictionary.Packet.H
#check CutOverlaps.Dictionary.Packet.as_mesh
#check CutOverlaps.Dictionary.Packet.change_frame
#check CutOverlaps.Dictionary.Packet.project
#check CutOverlaps.Dictionary.Packet.axis
#check CutOverlaps.Dictionary.Packet.axis_norm
#check CutOverlaps.Dictionary.Packet.axis_coord
#check CutOverlaps.Dictionary.Packet.project_read
#check CutOverlaps.Dictionary.Packet.axis_eigen
#check CutOverlaps.Dictionary.Packet.Leading
#check CutOverlaps.Dictionary.Packet.leading
#check CutOverlaps.Dictionary.Packet.exists_leading
#check CutOverlaps.Dictionary.Packet.commute_reflection
#check CutOverlaps.Dictionary.Packet.aligned_leading

/- Short-packet gain at the original grid. -/
#check CutOverlaps.Dictionary.Packet.loss
#check CutOverlaps.Dictionary.Packet.noisy
#check CutOverlaps.Dictionary.Packet.frame_gain
#check CutOverlaps.Dictionary.Packet.dyadic_gain
#check CutOverlaps.Dictionary.Packet.from_refinement

/- Dyadic increments and stability under shifts. -/
#check CutOverlaps.Dictionary.Packet.increment
#check CutOverlaps.Dictionary.Packet.observation
#check CutOverlaps.Dictionary.Packet.read_price
#check CutOverlaps.Dictionary.Packet.refine_observation
#check CutOverlaps.Dictionary.Packet.increment_eq
#check CutOverlaps.Dictionary.Packet.rescale
#check CutOverlaps.Dictionary.Packet.increment_scale
#check CutOverlaps.Dictionary.Packet.sum_carry
#check CutOverlaps.Dictionary.Packet.known_shift
#check CutOverlaps.Dictionary.Packet.known_noise
#check CutOverlaps.Dictionary.Packet.perturb
#check CutOverlaps.Dictionary.Packet.translated_increment
#check CutOverlaps.Dictionary.Packet.coordinate_moment
#check CutOverlaps.Dictionary.Packet.coarseLoss
#check CutOverlaps.Dictionary.Packet.vector_price
#check CutOverlaps.Dictionary.Packet.coarse_noise
#check CutOverlaps.Dictionary.Packet.oneCell
#check CutOverlaps.Dictionary.Packet.coarse_sum

/- Selection and independence of the unused variables. -/
#check CutOverlaps.Dictionary.Packet.thin
#check CutOverlaps.Dictionary.Packet.amount
#check CutOverlaps.Dictionary.Packet.thin_value
#check CutOverlaps.Dictionary.Packet.thin_energy
#check CutOverlaps.Dictionary.Packet.thin_zeroMean
#check CutOverlaps.Dictionary.Packet.thin_short
#check CutOverlaps.Dictionary.Packet.bounded_amount
#check CutOverlaps.Dictionary.Packet.selection
#check CutOverlaps.Dictionary.Packet.exchange_independence
#check CutOverlaps.Dictionary.Packet.cross
#check CutOverlaps.Dictionary.Packet.splitPair
#check CutOverlaps.Dictionary.Packet.split_probability
#check CutOverlaps.Dictionary.Packet.remainder
#check CutOverlaps.Dictionary.Packet.remainder_sum
#check CutOverlaps.Dictionary.Packet.remainder_independent
#check CutOverlaps.Dictionary.Packet.retain
#check CutOverlaps.Dictionary.Packet.selectionLoss
#check CutOverlaps.Dictionary.Packet.successful
#check CutOverlaps.Dictionary.Packet.cell_zero
#check CutOverlaps.Dictionary.Packet.baseline

/- Projection errors and activation. -/
#check CutOverlaps.Dictionary.Packet.gap
#check CutOverlaps.Dictionary.Packet.gap_of_rates
#check CutOverlaps.Dictionary.Packet.overhead
#check CutOverlaps.Dictionary.Packet.realised_gain
#check CutOverlaps.Dictionary.Packet.activation

/- Actual models of conditional laws. -/
#check CutOverlaps.Dictionary.Packet.localLaw
#check CutOverlaps.Dictionary.Packet.sample_law
#check CutOverlaps.Dictionary.Packet.local_unique
#check CutOverlaps.Dictionary.Packet.local_price
#check CutOverlaps.Dictionary.Packet.local_increment
#check CutOverlaps.Dictionary.Packet.local_pair
#check CutOverlaps.Dictionary.Packet.box
#check CutOverlaps.Dictionary.Packet.box_mass
#check CutOverlaps.Dictionary.Packet.box_weight
#check CutOverlaps.Dictionary.Packet.local_pi
#check CutOverlaps.Dictionary.Packet.localValue
#check CutOverlaps.Dictionary.Packet.localH
#check CutOverlaps.Dictionary.Packet.mean_localH
#check CutOverlaps.Dictionary.Packet.mean_increment
#check CutOverlaps.Dictionary.Packet.averaged_bound
#check CutOverlaps.Dictionary.Packet.realised_bound
#check CutOverlaps.Dictionary.Packet.lattice
#check CutOverlaps.Dictionary.Packet.lattice_mesh
#check CutOverlaps.Dictionary.Packet.lattice_shift
#check CutOverlaps.Dictionary.Packet.current
#check CutOverlaps.Dictionary.Packet.currentCell
#check CutOverlaps.Dictionary.Packet.current_inside
#check CutOverlaps.Dictionary.Packet.currentH
#check CutOverlaps.Dictionary.Packet.current_price
#check CutOverlaps.Dictionary.Packet.mean_current

/- Conditional old rows and their trace. -/
#check CutOverlaps.Dictionary.Packet.row
#check CutOverlaps.Dictionary.Packet.row_mass
#check CutOverlaps.Dictionary.Packet.row_live
#check CutOverlaps.Dictionary.Packet.rowLaw
#check CutOverlaps.Dictionary.Packet.row_known
#check CutOverlaps.Dictionary.Packet.row_fraction
#check CutOverlaps.Dictionary.Packet.row_mean
#check CutOverlaps.Dictionary.Packet.shift
#check CutOverlaps.Dictionary.Packet.offset
#check CutOverlaps.Dictionary.Packet.block
#check CutOverlaps.Dictionary.Packet.block_value
#check CutOverlaps.Dictionary.Packet.block_live
#check CutOverlaps.Dictionary.Packet.block_zero
#check CutOverlaps.Dictionary.Packet.variance
#check CutOverlaps.Dictionary.Packet.block_trace
#check CutOverlaps.Dictionary.Packet.refined
#check CutOverlaps.Dictionary.Packet.block_width
#check CutOverlaps.Dictionary.Packet.refined_of_diameter
#check CutOverlaps.Dictionary.Packet.tiles
#check CutOverlaps.Dictionary.Packet.cells
#check CutOverlaps.Dictionary.Packet.blocks
#check CutOverlaps.Dictionary.Packet.positions
#check CutOverlaps.Dictionary.Packet.drift
#check CutOverlaps.Dictionary.Packet.old
#check CutOverlaps.Dictionary.Packet.totalVariance
#check CutOverlaps.Dictionary.Packet.blocks_live
#check CutOverlaps.Dictionary.Packet.blocks_zero
#check CutOverlaps.Dictionary.Packet.blocks_value
#check CutOverlaps.Dictionary.Packet.blocks_trace
#check CutOverlaps.Dictionary.Packet.diameter
#check CutOverlaps.Dictionary.Packet.blocks_short

/- One joint history and its entropy gain. -/
#check CutOverlaps.Dictionary.Packet.history
#check CutOverlaps.Dictionary.Packet.history_eq
#check CutOverlaps.Dictionary.Packet.current_live
#check CutOverlaps.Dictionary.Packet.lift
#check CutOverlaps.Dictionary.Packet.conditional
#check CutOverlaps.Dictionary.Packet.combined
#check CutOverlaps.Dictionary.Packet.decomposition
#check CutOverlaps.Dictionary.Packet.marginal_income
#check CutOverlaps.Dictionary.Packet.current_gap
#check CutOverlaps.Dictionary.Packet.packet_income

/- Averaging over active groups and a long window. -/
#check CutOverlaps.Dictionary.Packet.subTrace
#check CutOverlaps.Dictionary.Packet.hot
#check CutOverlaps.Dictionary.Packet.fraction
#check CutOverlaps.Dictionary.Packet.incidence
#check CutOverlaps.Dictionary.Packet.subTrace_nn
#check CutOverlaps.Dictionary.Packet.subTrace_total
#check CutOverlaps.Dictionary.Packet.fraction_le
#check CutOverlaps.Dictionary.Packet.fraction_trace
#check CutOverlaps.Dictionary.Packet.mean_fraction
#check CutOverlaps.Dictionary.Packet.amplify
#check CutOverlaps.Dictionary.Packet.tags
#check CutOverlaps.Dictionary.Packet.tags_diameter
#check CutOverlaps.Dictionary.Packet.tags_trace
#check CutOverlaps.Dictionary.Packet.activeRate
#check CutOverlaps.Dictionary.Packet.at_grid
#check CutOverlaps.Dictionary.Packet.first_free
#check CutOverlaps.Dictionary.Packet.increment_independent
#check CutOverlaps.Dictionary.Packet.cost_independent
#check CutOverlaps.Dictionary.Packet.drift_cost
#check CutOverlaps.Dictionary.Packet.telescope
#check CutOverlaps.Dictionary.Packet.credit
#check CutOverlaps.Dictionary.Packet.long_gain

/- Information processing with real grid labels. -/
#check CutOverlaps.Dictionary.Packet.independent_condition
#check CutOverlaps.Dictionary.Packet.processing
#check CutOverlaps.Dictionary.Packet.diminishing

/- Independent groups and their marginal prices. -/
#check CutOverlaps.Dictionary.Packet.members
#check CutOverlaps.Dictionary.Packet.piece
#check CutOverlaps.Dictionary.Packet.pile
#check CutOverlaps.Dictionary.Packet.pile_all
#check CutOverlaps.Dictionary.Packet.piece_cross
#check CutOverlaps.Dictionary.Packet.pile_cross
#check CutOverlaps.Dictionary.Packet.addPiece
#check CutOverlaps.Dictionary.Packet.addPile
#check CutOverlaps.Dictionary.Packet.pile_free
#check CutOverlaps.Dictionary.Packet.bill
#check CutOverlaps.Dictionary.Packet.add_one
#check CutOverlaps.Dictionary.Packet.pile_budget

/- Window charge for arbitrary groups. -/
#check CutOverlaps.Dictionary.Packet.budget
#check CutOverlaps.Dictionary.Packet.charged

/- Actual replicas of a product of nonidentical rows. -/
#check CutOverlaps.Dictionary.Packet.pairIndex
#check CutOverlaps.Dictionary.Packet.owner
#check CutOverlaps.Dictionary.Packet.slot
#check CutOverlaps.Dictionary.Packet.repeatRows
#check CutOverlaps.Dictionary.Packet.flatten
#check CutOverlaps.Dictionary.Packet.expand
#check CutOverlaps.Dictionary.Packet.replicas
#check CutOverlaps.Dictionary.Packet.group_sum
#check CutOverlaps.Dictionary.Packet.batch
#check CutOverlaps.Dictionary.Packet.instance_mass
#check CutOverlaps.Dictionary.Packet.expand_law
#check CutOverlaps.Dictionary.Packet.group_law
#check CutOverlaps.Dictionary.Packet.oldRate
#check CutOverlaps.Dictionary.Packet.equal_rates
#check CutOverlaps.Dictionary.Packet.pair_law
#check CutOverlaps.Dictionary.Packet.onePrice
#check CutOverlaps.Dictionary.Packet.equal_price

/- The one-copy window budget. -/
#check CutOverlaps.Dictionary.Packet.one_copy

/- Restriction of a row and the physical-product conditional law. -/
#check CutOverlaps.Dictionary.Packet.partLaw
#check CutOverlaps.Dictionary.Packet.part_known
#check CutOverlaps.Dictionary.Packet.related
#check CutOverlaps.Dictionary.Packet.raw
#check CutOverlaps.Dictionary.Packet.restrict_raw
#check CutOverlaps.Dictionary.Packet.row_size
#check CutOverlaps.Dictionary.Packet.scale_raw
#check CutOverlaps.Dictionary.Packet.restrict_mean
#check CutOverlaps.Dictionary.Packet.restrict_average
#check CutOverlaps.Dictionary.Packet.restrict_center
#check CutOverlaps.Dictionary.Packet.restrict_variance
#check CutOverlaps.Dictionary.Packet.nested
#check CutOverlaps.Dictionary.Packet.zero_variance
#check CutOverlaps.Dictionary.Packet.local_average
#check CutOverlaps.Dictionary.Packet.local_mass
#check CutOverlaps.Dictionary.Packet.rows
#check CutOverlaps.Dictionary.Packet.original
#check CutOverlaps.Dictionary.Packet.rows_law
#check CutOverlaps.Dictionary.Packet.rows_live
#check CutOverlaps.Dictionary.Packet.rows_member
#check CutOverlaps.Dictionary.Packet.useOld
#check CutOverlaps.Dictionary.Packet.traceAt
#check CutOverlaps.Dictionary.Packet.eventAt
#check CutOverlaps.Dictionary.Packet.trace_rows
#check CutOverlaps.Dictionary.Packet.rate_rows

/- Resampling the current row and identifying the terminal entropy. -/
#check CutOverlaps.Dictionary.Packet.refresh
#check CutOverlaps.Dictionary.Packet.joint
#check CutOverlaps.Dictionary.Packet.joint_atom
#check CutOverlaps.Dictionary.Packet.refresh_mass
#check CutOverlaps.Dictionary.Packet.refresh_law
#check CutOverlaps.Dictionary.Packet.updated
#check CutOverlaps.Dictionary.Packet.readCurrent
#check CutOverlaps.Dictionary.Packet.partialSum
#check CutOverlaps.Dictionary.Packet.masked_sum
#check CutOverlaps.Dictionary.Packet.without_current
#check CutOverlaps.Dictionary.Packet.joint_value
#check CutOverlaps.Dictionary.Packet.joint_price
#check CutOverlaps.Dictionary.Packet.panel
#check CutOverlaps.Dictionary.Packet.panel_eq
#check CutOverlaps.Dictionary.Packet.actual
#check CutOverlaps.Dictionary.Packet.chance
#check CutOverlaps.Dictionary.Packet.chance_eq
#check CutOverlaps.Dictionary.Packet.observedPrice
#check CutOverlaps.Dictionary.Packet.terminal
#check CutOverlaps.Dictionary.Packet.terminal_eq
#check CutOverlaps.Dictionary.Packet.charge
#check CutOverlaps.Dictionary.Packet.tests
#check CutOverlaps.Dictionary.Packet.errors
#check CutOverlaps.Dictionary.Packet.physical

/- A single physical reference history. -/
#check CutOverlaps.Dictionary.Frames.literal_history
#check CutOverlaps.Dictionary.Frames.history_live
#check CutOverlaps.Dictionary.Frames.priceChance
#check CutOverlaps.Dictionary.Frames.match_rate
#check CutOverlaps.Dictionary.Frames.match_chance
#check CutOverlaps.Dictionary.Frames.partialValue
#check CutOverlaps.Dictionary.Frames.endCharge
#check CutOverlaps.Dictionary.Frames.match_end
#check CutOverlaps.Dictionary.Frames.holds
#check CutOverlaps.Dictionary.Frames.currentRows
#check CutOverlaps.Dictionary.Frames.window

/- The cost of overlapping prediction windows under a change of law. -/
#check CutOverlaps.Dictionary.History.bank
#check CutOverlaps.Dictionary.History.early
#check CutOverlaps.Dictionary.History.deposit
#check CutOverlaps.Dictionary.History.portfolio
#check CutOverlaps.Dictionary.History.adapted
#check CutOverlaps.Dictionary.History.observable
#check CutOverlaps.Dictionary.History.localBound
#check CutOverlaps.Dictionary.History.step
#check CutOverlaps.Dictionary.History.bound
#check CutOverlaps.Dictionary.History.charge
#check CutOverlaps.Dictionary.History.chord
#check CutOverlaps.Dictionary.History.forecast
#check CutOverlaps.Dictionary.History.tilt
#check CutOverlaps.Dictionary.History.tilted
#check CutOverlaps.Dictionary.History.exchange
#check CutOverlaps.Dictionary.History.indicator
#check CutOverlaps.Dictionary.History.average

/- The interior test and its exact forecast. -/
#check CutOverlaps.Dictionary.Frames.interior
#check CutOverlaps.Dictionary.Frames.old
#check CutOverlaps.Dictionary.Frames.interior_known
#check CutOverlaps.Dictionary.Frames.old_iff
#check CutOverlaps.Dictionary.Frames.interior_holds
#check CutOverlaps.Dictionary.Frames.hit
#check CutOverlaps.Dictionary.Frames.shifted
#check CutOverlaps.Dictionary.Frames.quoted
#check CutOverlaps.Dictionary.Frames.hit_unit
#check CutOverlaps.Dictionary.Frames.shifted_unit
#check CutOverlaps.Dictionary.Frames.shifted_visible
#check CutOverlaps.Dictionary.Frames.quoted_eq

/- Boundary strips of the physical clocks. -/
#check CutOverlaps.Dictionary.Frames.excess_nn
#check CutOverlaps.Dictionary.Frames.shifted_transfer
#check CutOverlaps.Dictionary.Frames.strip
#check CutOverlaps.Dictionary.Frames.strip_nn
#check CutOverlaps.Dictionary.Frames.strip_cost
#check CutOverlaps.Dictionary.Frames.boundary
#check CutOverlaps.Dictionary.Frames.boundary_nn
#check CutOverlaps.Dictionary.Frames.boundary_total
#check CutOverlaps.Dictionary.Frames.crossed
#check CutOverlaps.Dictionary.Frames.late
#check CutOverlaps.Dictionary.Frames.shifted_gap
#check CutOverlaps.Dictionary.Frames.levelCount
#check CutOverlaps.Dictionary.Frames.buffer
#check CutOverlaps.Dictionary.Frames.displaced
#check CutOverlaps.Dictionary.Frames.meanCount
#check CutOverlaps.Dictionary.Frames.count_transfer

/- Finite parameters and the two remaining local costs. -/
#check CutOverlaps.Dictionary.Frames.Pace
#check CutOverlaps.Dictionary.Frames.Pace.span
#check CutOverlaps.Dictionary.Frames.Pace.delay
#check CutOverlaps.Dictionary.Frames.Pace.weight
#check CutOverlaps.Dictionary.Frames.Pace.fixed
#check CutOverlaps.Dictionary.Frames.Pace.delayed
#check CutOverlaps.Dictionary.Frames.Pace.within
#check CutOverlaps.Dictionary.Frames.Pace.positive
#check CutOverlaps.Dictionary.Frames.Pace.fixed_nn
#check CutOverlaps.Dictionary.Frames.due
#check CutOverlaps.Dictionary.Frames.booked
#check CutOverlaps.Dictionary.Frames.accrued
#check CutOverlaps.Dictionary.Frames.due_bound

/- Summation over starting times and physical shifts. -/
#check CutOverlaps.Dictionary.Frames.invoice
#check CutOverlaps.Dictionary.Frames.quotations
#check CutOverlaps.Dictionary.Frames.below
#check CutOverlaps.Dictionary.Frames.above
#check CutOverlaps.Dictionary.Frames.allocation
#check CutOverlaps.Dictionary.Frames.mean_bound
#check CutOverlaps.Dictionary.Frames.count_point
#check CutOverlaps.Dictionary.Frames.all_prices

/-!
## Single-copy entropy cost

The gain is summed over valid starts and integrated under the actual
spelling law. Its two local component entropies use the independent law
on exactly the same history and current-row cells as the packet test.
The leading constant is fixed before the span. At a fixed positive span
the error is uniform in all offsets, shifts and numbers of superblocks.
This settles the gain term of the previous allocation. The next
section treats its projection error.
-/

/- The single-copy bill with the literal Divide schedule. -/
#print CutOverlaps.Dictionary.gainAmount
#print CutOverlaps.Dictionary.invoiced
#check CutOverlaps.Dictionary.invoice_eq
#check CutOverlaps.Dictionary.actual_gain
#check CutOverlaps.Dictionary.divide_gain
#check CutOverlaps.Dictionary.gain_invoice
#check CutOverlaps.Dictionary.gain_average

/- Current spell, shifted physical anchor and compatibility with the packet test. -/
#check CutOverlaps.Dictionary.Layout.productAt
#check CutOverlaps.Dictionary.Layout.tickAt
#print CutOverlaps.Dictionary.Layout.current
#check CutOverlaps.Dictionary.Layout.current.unique
#check CutOverlaps.Dictionary.Layout.interior_iff
#check CutOverlaps.Dictionary.Layout.current.fresh
#check CutOverlaps.Dictionary.Layout.current.old
#print CutOverlaps.Dictionary.Layout.anchor
#check CutOverlaps.Dictionary.Layout.residue
#check CutOverlaps.Dictionary.Layout.debit
#check CutOverlaps.Dictionary.Layout.outlay
#check CutOverlaps.Dictionary.Layout.rebate
#print CutOverlaps.Dictionary.Layout.gain
#check CutOverlaps.Dictionary.Layout.current.target_eq
#check CutOverlaps.Dictionary.Layout.current.due
#check CutOverlaps.Dictionary.Layout.interior_tail
#check CutOverlaps.Dictionary.Layout.total_read
#check CutOverlaps.Dictionary.Layout.actual_room

/- Natural-grid entropy given the exact similarity multiplier. -/
#print CutOverlaps.Dictionary.Natural.conditioned
#check CutOverlaps.Dictionary.Natural.bounded_read
#check CutOverlaps.Dictionary.Natural.joint_defect
#check CutOverlaps.Dictionary.Natural.prefix_bill
#check CutOverlaps.Dictionary.Natural.suffix_bill
#check CutOverlaps.Dictionary.Natural.gross_subadd
#check CutOverlaps.Dictionary.Natural.exists_limit
#check CutOverlaps.Dictionary.Natural.eventual_spread

/- Changing measure for three bounded predictions, and the terminal bill. -/
#check CutOverlaps.Dictionary.Tariff.estimate
#check CutOverlaps.Dictionary.Ledger.exchange
#check CutOverlaps.Dictionary.Ledger.test_mean
#check CutOverlaps.Dictionary.Ledger.cost_bound
#check CutOverlaps.Dictionary.Ledger.rough_cost
#check CutOverlaps.Dictionary.Ledger.center
#check CutOverlaps.Dictionary.Frames.motion_budget
#check CutOverlaps.Dictionary.Frames.subtotal
#check CutOverlaps.Dictionary.Window.tests
#check CutOverlaps.Dictionary.Window.translated
#check CutOverlaps.Dictionary.Window.bid_total
#check CutOverlaps.Dictionary.Window.end_total
#check CutOverlaps.Dictionary.Layout.final_charge
#check CutOverlaps.Dictionary.Layout.end_ledger

/- The current conditional law and the exact charge of the selected spell. -/
#check CutOverlaps.Dictionary.Layout.model
#check CutOverlaps.Dictionary.Layout.model_atom
#check CutOverlaps.Dictionary.Layout.model_entropy
#check CutOverlaps.Dictionary.Layout.model_forecast
#check CutOverlaps.Dictionary.Layout.announced_visible
#check CutOverlaps.Dictionary.Layout.announced_cost
#print CutOverlaps.Dictionary.Layout.prefixInfo
#print CutOverlaps.Dictionary.Layout.rowTick
#check CutOverlaps.Dictionary.Layout.current.row_model
#check CutOverlaps.Dictionary.Layout.digits_true
#check CutOverlaps.Dictionary.Layout.row_step
#check CutOverlaps.Dictionary.Layout.paid_step
#check CutOverlaps.Dictionary.Layout.row_telescope
#check CutOverlaps.Dictionary.Layout.last_recovery
#check CutOverlaps.Dictionary.Layout.charged_word
#check CutOverlaps.Dictionary.Layout.chain_cost
#check CutOverlaps.Dictionary.Layout.spelling_budget
#check CutOverlaps.Dictionary.Layout.payment_total
#check CutOverlaps.Dictionary.Layout.paid_rows

/- Leading coefficients, finite estimate and uniform threshold in the shortest word length. -/
#print CutOverlaps.Dictionary.Layout.singleGain
#check CutOverlaps.Dictionary.Layout.invoice_gain
#print CutOverlaps.Dictionary.Layout.startRate
#print CutOverlaps.Dictionary.Layout.movementRate
#print CutOverlaps.Dictionary.Layout.dependenceRate
#print CutOverlaps.Dictionary.Layout.cutPrice
#check CutOverlaps.Dictionary.Layout.single_bound
#print CutOverlaps.Dictionary.Layout.leading
#check CutOverlaps.Dictionary.Layout.leading_pos
#check CutOverlaps.Dictionary.Layout.uniform_gain

/-!
## Projection errors on the same rows

Each claim is tested against one direction fixed on a conditional
law. The threshold is uniform in the other parameters of the packet.
After the packet has been fixed, the spelling threshold is uniform
in the number of blocks and in all deterministic offsets and shifts.
-/

#print CutOverlaps.Dictionary.Packet.directionLoss
#print CutOverlaps.Dictionary.projectionBill
#print CutOverlaps.Dictionary.SmallProjection
#check CutOverlaps.Dictionary.Layout.both_costs
#check CutOverlaps.Dictionary.Frames.Pace.tune
#check CutOverlaps.Dictionary.schedule_count
#check CutOverlaps.Dictionary.SmallProjection.pointwise
#check CutOverlaps.Dictionary.SmallProjection.absolute

/- Forecast, fixed-law direction selection, and the entropy of hidden marks. -/
#check CutOverlaps.Dictionary.Packet.quote_lower
#check CutOverlaps.Dictionary.History.hidden
#check CutOverlaps.Dictionary.Layout.projection_price
#check CutOverlaps.Dictionary.Layout.relative_bound
#check CutOverlaps.Dictionary.Layout.time_mean
#check CutOverlaps.Dictionary.Layout.endpoint_price
#check CutOverlaps.Dictionary.Layout.uniform_projection
#print CutOverlaps.Dictionary.TrueShortfall
#check CutOverlaps.Dictionary.TrueShortfall.projection

/- Deterministic letter cuts, overshoots and future-dependent finite labels. -/
#check CutOverlaps.Dictionary.Layout.crossing_account
#check CutOverlaps.Dictionary.Layout.geometric_account
#print CutOverlaps.Dictionary.StationaryCut.finiteProfile
#check CutOverlaps.Dictionary.StationaryCut.finiteProfile.trueShortfall
#check CutOverlaps.Dictionary.StationaryCut.finiteProfile.absolute
#print CutOverlaps.Dictionary.Past.complete
#print CutOverlaps.Dictionary.Past.commonLower
#print CutOverlaps.Dictionary.Past.profile
#check CutOverlaps.Dictionary.Past.cut_atom
#check CutOverlaps.Dictionary.Past.profile.finite
#check CutOverlaps.Dictionary.Past.profile.projection
#check CutOverlaps.Dictionary.Past.profile.absolute

/-!
## From one-copy lower information tails to the conditional profile

The independent cut is absolutely continuous with respect to the
original process. Its converse is a theorem. The cutoff for the
change of law is chosen before the direction and the grid.
-/
#check MobiusOverlaps.Cuts.Process.reverse_cut
#check CutOverlaps.Dictionary.Past.select_exception
#check CutOverlaps.Dictionary.Past.splice_choose
#check CutOverlaps.Dictionary.Past.common_budget
#check CutOverlaps.Dictionary.Past.marginal_transfer
#check CutOverlaps.Dictionary.Past.lowerTail.profile
#check CutOverlaps.Dictionary.Past.single_tail
#print CutOverlaps.Dictionary.Past.projectedCell
#print CutOverlaps.Dictionary.Past.projectedTail
#check CutOverlaps.Dictionary.Past.projected_result
#check CutOverlaps.Dictionary.Past.subcritical_absolute

/-!
## Fixed quotients and short-word tests

In general the directional tail input can be supplied by finitely
many weighted short-word lists. For signed scalar letters, the inputs
reduce to exact dimension of the coded law and, at dimension at least
one, the separately strict gaps at fixed quotients. There is no common
gap assumption in that theorem. The last two sections cover
general rotations via direction-dependent prices.
-/
#print CutOverlaps.Dictionary.Past.Chart
#print CutOverlaps.Dictionary.Past.compatible
#print CutOverlaps.Dictionary.Past.permits
#print CutOverlaps.Dictionary.Past.viable
#check CutOverlaps.Dictionary.Past.tree_mass
#check CutOverlaps.Dictionary.Past.typical_discount
#check CutOverlaps.Dictionary.Past.typically_funded
#check CutOverlaps.Dictionary.Past.view_pull
#check CutOverlaps.Dictionary.Past.permitted_tree
#check CutOverlaps.Dictionary.Past.word_tail
#check CutOverlaps.Dictionary.Past.finite_charts
#check CutOverlaps.Dictionary.Past.one_chart
#check CutOverlaps.Dictionary.Past.invariant_tail
#check CutOverlaps.Dictionary.Past.invariant_result
#check CutOverlaps.Dictionary.Past.scalar_rate
#check CutOverlaps.Dictionary.Past.signed_result

/-!
## Prefix-dependent directions and two short-word prices

Every prefix determines a new direction before the next block.
The high rebate has a fixed positive probability in each direction.
The lower rebate may approach the critical value, with zero used
at dimension one. All probabilities concern a single fixed direction
at a time. No common set of winning words is required.

The two-price criterion implies a uniform projected information tail,
then small projection error and absolute rarity under the preceding
dimension and rotation assumptions. The next section derives the two
short-word tail bounds and the compatible lists from invariant
quotient dimensions.
-/
#print CutOverlaps.Dictionary.Past.Dynamic.Policy
#print CutOverlaps.Dictionary.Past.Dynamic.above
#print CutOverlaps.Dictionary.Past.Dynamic.below
#print CutOverlaps.Dictionary.Past.Dynamic.lowerTier
#print CutOverlaps.Dictionary.Past.Dynamic.twoTails
#print CutOverlaps.Dictionary.Past.Dynamic.price
#print CutOverlaps.Dictionary.Past.Dynamic.fits
#print CutOverlaps.Dictionary.Past.Dynamic.twoPrices
#check CutOverlaps.Dictionary.Past.Dynamic.common_floor
#check CutOverlaps.Dictionary.Past.Dynamic.selected_floor
#check CutOverlaps.Dictionary.Past.Dynamic.many_visits
#check CutOverlaps.Dictionary.Past.Dynamic.few_visits
#check CutOverlaps.Dictionary.Past.Dynamic.profitable
#check CutOverlaps.Dictionary.Past.Dynamic.normal_at
#check CutOverlaps.Dictionary.Past.Dynamic.permitted_tree
#check CutOverlaps.Dictionary.Past.Dynamic.net_tail
#check CutOverlaps.Dictionary.Past.Dynamic.twoPrices.of_approximation
#check CutOverlaps.Dictionary.Past.Dynamic.twoPrices.projected
#check CutOverlaps.Dictionary.Past.Dynamic.twoPrices.result

/-!
## Strict gaps at invariant quotients

Use the actual coded law and orthogonal projections to Vᗮ. A fixed
normal determines the span of its inverse word orbit. At that one
invariant plane the dimension gap is used separately. A finite open
cover then makes both directional estimates uniform over the sphere.

The four closed-ball estimates hold for each fixed positive radius
multiple. The increment and its probability in the first estimate
are chosen before this multiple. The exponential intersection estimate
applies after removal of the two exceptional sets.

In the literal short-word construction the centre is the prefix
translation at zero. All sufficiently long words use the same
comparison speed at a given lower tier. The two prices supply the
preceding dynamic criterion. The final rarity statements retain
the zero-rate hypothesis on the linear products. The projected tail
and both price bounds do not use this hypothesis.
-/
#print CutOverlaps.Dictionary.Past.Quotient.invariant
#print CutOverlaps.Dictionary.Past.Quotient.perpendicular
#print CutOverlaps.Dictionary.Past.Quotient.properGap
#print CutOverlaps.Dictionary.Past.Quotient.imageGap
#print CutOverlaps.Dictionary.Past.Quotient.massAt
#print CutOverlaps.Dictionary.Past.Quotient.centres
#print CutOverlaps.Dictionary.Past.Quotient.prefixMap
#print CutOverlaps.Dictionary.Past.Quotient.predecessors
#check CutOverlaps.Dictionary.Past.Quotient.orbit_basis
#check CutOverlaps.Dictionary.Past.Quotient.plane_invariant
#check CutOverlaps.Dictionary.Past.Quotient.line_projection
#check CutOverlaps.Dictionary.Past.Quotient.stable_quotient
#check CutOverlaps.Dictionary.Past.Quotient.prefix_dominated
#check CutOverlaps.Dictionary.Past.Quotient.delete_bound
#check CutOverlaps.Dictionary.Past.Quotient.exponential_box
#check CutOverlaps.Dictionary.Past.Quotient.local_high
#check CutOverlaps.Dictionary.Past.Quotient.uniform_higher
#check CutOverlaps.Dictionary.Past.Quotient.high_mass_bound
#check CutOverlaps.Dictionary.Past.Quotient.low_tail
#check CutOverlaps.Dictionary.Past.Quotient.nearby
#check CutOverlaps.Dictionary.Past.Quotient.predecessors_decay
#print CutOverlaps.Dictionary.Past.Quotient.wordCentre
#print CutOverlaps.Dictionary.Past.Quotient.test
#print CutOverlaps.Dictionary.Past.Quotient.credit
#print CutOverlaps.Dictionary.Past.Quotient.centredPrice
#check CutOverlaps.Dictionary.Past.Quotient.credit_late
#check CutOverlaps.Dictionary.Past.Quotient.test_mass
#check CutOverlaps.Dictionary.Past.Quotient.centred_credit_bound
#check CutOverlaps.Dictionary.Past.Quotient.centred_kraft
#check CutOverlaps.Dictionary.Past.Quotient.centred_positive
#check CutOverlaps.Dictionary.Past.Quotient.all_lengths
#check CutOverlaps.Dictionary.Past.Quotient.centred_prices
#check CutOverlaps.Dictionary.Past.Quotient.image_projected
#check CutOverlaps.Dictionary.Past.Quotient.point_quotient
#check CutOverlaps.Dictionary.Past.Quotient.image_result
#check CutOverlaps.Dictionary.Past.Quotient.proper_result
