import CutOverlaps
import Lean.Util.CollectAxioms
import DistinctPressure.CollisionSum.Hamming
import HolomorphicOverlaps.PlanePrescribed
import MobiusOverlaps.ConditionalPositive
import MobiusOverlaps.Mutual
import MobiusOverlaps.TotalErgodicity
import Verified.Attractors
import Verified.Boundary
import Verified.Compatibility
import Verified.Conformal
import Verified.Domain
import Verified.Line
import Verified.Similarity

/-!
Each pair gives the expected source module and theorem.
The seven reader files are copied byte for byte into Verified/ before compiling.
-/

open Lean

run_cmd do
  let env ← getEnv
  let expected : Array (Name × Name) := #[
    (`CutOverlaps.AtlasCollisions, `CutOverlaps.History.Sets.Shield.Plan.guard),
    (`CutOverlaps.AtlasEscape, `CutOverlaps.PlaceSelect.Flags.Escape.code_escape),
    (`CutOverlaps.AtlasInverse, `CutOverlaps.History.Disks.Reading.reverse),
    (`CutOverlaps.AtlasMultipliers, `CutOverlaps.Connector.positive),
    (`CutOverlaps.AtlasMultipliers, `CutOverlaps.Connector.prescribed),
    (`CutOverlaps.AtlasObservation, `CutOverlaps.History.Sets.Scan.Sampled.actual),
    (`CutOverlaps.AtlasReadings, `CutOverlaps.Lorentz.Pulse.derivative_law),
    (`CutOverlaps.AtlasScales, `CutOverlaps.History.Sets.Scan.Sampled.applied),
    (`CutOverlaps.AtlasWeights, `CutOverlaps.PlaceSelect.Corridor.allowed),
    (`CutOverlaps.AtlasWeights, `CutOverlaps.PlaceSelect.Projective.original_chart),
    (`CutOverlaps.BandsCosets, `CutOverlaps.Dictionary.MetricCode.Resolution.compact),
    (`CutOverlaps.BandsEstimates, `CutOverlaps.Dictionary.MetricCode.Resolution.lipschitz),
    (`CutOverlaps.BandsEstimates, `CutOverlaps.Dictionary.MetricCode.Resolution.polynomial),
    (`CutOverlaps.BorderExamples, `CutOverlaps.History.Junction.Border.attain_vanishing),
    (`CutOverlaps.BorderLimit, `CutOverlaps.History.Junction.Cost.Sharp.Intersection.rigid),
    (`CutOverlaps.BorderLimit, `CutOverlaps.History.Junction.Cost.Sharp.Intersection.rigid_all),
    (`CutOverlaps.BorderOrderBounds, `CutOverlaps.History.Junction.Cost.Sharp.of_all_orders),
    (`CutOverlaps.BorderOrderBounds, `CutOverlaps.History.Junction.Cost.Sharp.of_widths),
    (`CutOverlaps.BorderRecordTails, `CutOverlaps.History.Tail.Record.build),
    (`CutOverlaps.ChainCollisions, `CutOverlaps.Rows.many),
    (`CutOverlaps.ChainCoordinates, `CutOverlaps.Recover.transfer),
    (`CutOverlaps.ChainGate, `CutOverlaps.History.Switch.change_of_scale),
    (`CutOverlaps.ChainGrid, `CutOverlaps.History.Ordinary.tail),
    (`CutOverlaps.ChainGrowth, `CutOverlaps.GateGrowth.General.random_laws),
    (`CutOverlaps.ChainLabels, `CutOverlaps.History.Trial.base_label),
    (`CutOverlaps.ChainLines, `CutOverlaps.PlaceSelect.Pencil.real_selection),
    (`CutOverlaps.ChainPlaces, `CutOverlaps.PlaceSelect.Pencil.simultaneous),
    (`CutOverlaps.ChainPosterior, `CutOverlaps.History.Posterior.Range.labels),
    (`CutOverlaps.ChainSplices, `CutOverlaps.History.Trial.original_splice),
    (`CutOverlaps.ChainTransfer, `CutOverlaps.Chime.transfer),
    (`CutOverlaps.CoastCoordinates, `CutOverlaps.DiskExamples.coordinate),
    (`CutOverlaps.CoastCoordinates, `CutOverlaps.DiskExamples.example_on_disk),
    (`CutOverlaps.CoastExtensions, `CutOverlaps.Canopy.copies),
    (`CutOverlaps.CoastExtensions, `CutOverlaps.Canopy.copies_additive),
    (`CutOverlaps.CoastExtensions, `CutOverlaps.Canopy.graph),
    (`CutOverlaps.CoastExtensions, `CutOverlaps.Canopy.graph_additive),
    (`CutOverlaps.CoastGaps, `CutOverlaps.Tandem.interval_of_gap),
    (`CutOverlaps.CoastObstruction, `CutOverlaps.Line.Obstruction.fixed_point),
    (`CutOverlaps.CoastReports, `CutOverlaps.History.Reporting.interval),
    (`CutOverlaps.CoastReports, `CutOverlaps.History.Reporting.plane),
    (`CutOverlaps.CoastTrees, `CutOverlaps.History.Cube.curve_tree),
    (`CutOverlaps.CoastTrees, `CutOverlaps.History.Cube.line_tree),
    (`CutOverlaps.CoastTrees, `CutOverlaps.History.Cube.plane_tree),
    (`CutOverlaps.CoastUpper, `CutOverlaps.History.Upper.from_interval),
    (`CutOverlaps.ComparisonBrackets, `CutOverlaps.Dictionary.MetricCode.Infinitesimal.identities),
    (`CutOverlaps.ComparisonDifferences, `CutOverlaps.Dictionary.MetricCode.CompactTurn.kernel_le_differences),
    (`CutOverlaps.ComparisonModels, `CutOverlaps.Tandem.Table.many_tube),
    (`CutOverlaps.ComparisonModels, `CutOverlaps.Tandem.Table.plane),
    (`CutOverlaps.ComparisonModels, `CutOverlaps.Tandem.Table.tube),
    (`CutOverlaps.ConformalDensity, `CutOverlaps.Lorentz.OpenFamily.dense_representation),
    (`CutOverlaps.ConformalFreeCode, `CutOverlaps.Lorentz.OpenFamily.all_lengths),
    (`CutOverlaps.ConformalTesting, `CutOverlaps.Lorentz.Core.full_measure),
    (`CutOverlaps.HistoryMarkerReal, `CutOverlaps.History.Markers.real_markers),
    (`CutOverlaps.HistoryPosteriorTemplate, `CutOverlaps.History.Posterior.Template.sandwich),
    (`CutOverlaps.HistorySetsFree, `CutOverlaps.History.Sets.free_system),
    (`CutOverlaps.HistoryVarFinal, `CutOverlaps.History.Sets.distinct_map_pressure),
    (`CutOverlaps.JunctionMapRate, `CutOverlaps.History.Junction.Scheme.entropy_rates),
    (`CutOverlaps.JunctionMoments, `CutOverlaps.History.Junction.Touch.moment),
    (`CutOverlaps.JunctionResults, `CutOverlaps.History.Junction.Sharp.optimal),
    (`CutOverlaps.JunctionResults, `CutOverlaps.History.Junction.SimInput.critical),
    (`CutOverlaps.JunctionRotations, `CutOverlaps.History.Junction.Cost.orbit),
    (`CutOverlaps.PairOpenStatement, `RealMultipliers.OpenFamily.real_multipliers),
    (`CutOverlaps.PassageEdits, `CutOverlaps.History.Junction.Editing.transfer),
    (`CutOverlaps.PassageResults, `CutOverlaps.History.Junction.Rotor.Probe.stationary),
    (`CutOverlaps.PassageResults, `CutOverlaps.History.Junction.Whirl.stationary_rotations),
    (`CutOverlaps.PassageSkewProduct, `CutOverlaps.History.Junction.Rotor.bridge_tail),
    (`CutOverlaps.PassageSpan, `CutOverlaps.History.Junction.Span.conditional_span),
    (`CutOverlaps.PassageTargets, `CutOverlaps.History.Junction.Rotor.TwoEnds.targets),
    (`CutOverlaps.PassageWeights, `CutOverlaps.History.Junction.Rotor.Gaps.uniform),
    (`CutOverlaps.ScenePackets, `CutOverlaps.History.Junction.Mission.packets),
    (`CutOverlaps.SevenExample, `CutOverlaps.Seven.seven),
    (`CutOverlaps.SmoothingRecovery, `CutOverlaps.Dictionary.MetricCode.Glow.polynomial_noise),
    (`CutOverlaps.SmoothingUniformity, `CutOverlaps.Dictionary.MetricCode.Appendix.smoothing),
    (`CutOverlaps.SpeedsBounds, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.chart),
    (`CutOverlaps.SpeedsBounds, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.compatible),
    (`CutOverlaps.SpeedsBounds, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.derivative_bound),
    (`CutOverlaps.SpeedsBounds, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.envelope),
    (`CutOverlaps.SpeedsBounds, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.eventually_exact),
    (`CutOverlaps.SpeedsBounds, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.linear),
    (`CutOverlaps.SpeedsBounds, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.lipschitz),
    (`CutOverlaps.SpeedsBounds, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.local_bound),
    (`CutOverlaps.SpeedsCorrelations, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.correlation),
    (`CutOverlaps.SpeedsCorrelations, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.energy),
    (`CutOverlaps.SpeedsCorrelations, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.local_energy),
    (`CutOverlaps.SpeedsCorrelations, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.test_bound),
    (`CutOverlaps.SpeedsGraph, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.lift),
    (`CutOverlaps.SpeedsOperators, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.arc_formula),
    (`CutOverlaps.SpeedsSmoothing, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.compact),
    (`CutOverlaps.SpeedsSmoothing, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.normalizer),
    (`CutOverlaps.SpeedsSmoothing, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.power_price),
    (`CutOverlaps.SpeedsSmoothing, `CutOverlaps.Dictionary.MetricCode.LinearSpeed.sharp),
    (`CutOverlaps.StepsAmbient, `CutOverlaps.Dictionary.MetricCode.Ambient.normal),
    (`CutOverlaps.StepsAmbient, `CutOverlaps.Dictionary.MetricCode.Ambient.zero_rotations),
    (`CutOverlaps.StepsBackward, `CutOverlaps.History.Junction.Exchange.backward),
    (`CutOverlaps.StepsDeletion, `CutOverlaps.History.Junction.Delete.deletion),
    (`CutOverlaps.StepsPrefixes, `CutOverlaps.History.Junction.Opposite.result),
    (`CutOverlaps.StepsResampling, `CutOverlaps.Slots.Typical.resample),
    (`CutOverlaps.SurveyFlags, `CutOverlaps.PlaceSelect.Slopes.quotient),
    (`CutOverlaps.SurveyLocalization, `CutOverlaps.Lorentz.Survey.localization),
    (`CutOverlaps.SurveyLocalization, `CutOverlaps.Lorentz.Survey.precision),
    (`CutOverlaps.SurveyPerturbation, `CutOverlaps.Lorentz.Scope.table),
    (`CutOverlaps.TwoEnds, `CutOverlaps.two_ends),
    (`DistinctPressure.CollisionSum.Hamming, `DistinctPressure.CollisionSum.entropy_le_of_product_collision),
    (`HolomorphicOverlaps.PlanePrescribed, `HolomorphicOverlaps.DomainSystem.prescribed),
    (`MobiusOverlaps.ConditionalPositive, `MobiusOverlaps.Cuts.Process.finite_energy),
    (`MobiusOverlaps.Mutual, `MobiusOverlaps.Cuts.Process.mutual_cut),
    (`MobiusOverlaps.TotalErgodicity, `MobiusOverlaps.Cuts.Process.ergodic_power),
    (`Verified.Attractors, `AttractorCheck.interval),
    (`Verified.Attractors, `AttractorCheck.plane),
    (`Verified.Boundary, `BoundaryCheck.strict),
    (`Verified.Compatibility, `CompatibilityCheck.bounds),
    (`Verified.Compatibility, `CompatibilityCheck.compatible),
    (`Verified.Compatibility, `CompatibilityCheck.quarter),
    (`Verified.Conformal, `ConformalCheck.exterior),
    (`Verified.Conformal, `ConformalCheck.full),
    (`Verified.Conformal, `ConformalCheck.intrinsic),
    (`Verified.Conformal, `ConformalCheck.low_order),
    (`Verified.Domain, `DomainCheck.stationary),
    (`Verified.Line, `IntervalCheck.iid),
    (`Verified.Line, `IntervalCheck.periodic_equivalences),
    (`Verified.Line, `IntervalCheck.stationary),
    (`Verified.Similarity, `SimilarityCheck.spanning)
    ]
  let mut owners : NameMap Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    for n in data.constNames do
      owners := owners.insert n mod
  let mut audit : CollectAxioms.State := {}
  for (mod,n) in expected do
    let some owner := owners.find? n | throwError "missing declaration {n}"
    unless owner == mod do throwError "wrong file {n}, found {owner} instead of {mod}"
    let some ci := env.checked.get.find? n | throwError "missing constant {n}"
    if ci.isUnsafe then throwError "unsafe {n}"
    match ci with
    | .thmInfo _ => pure ()
    | _ => throwError "expected theorem {n}"
    let (_, st) := ((CollectAxioms.collect n).run env).run audit
    audit := st
    logInfo m!"Checked {mod} {n}"
  for ax in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "nonstandard axiom {ax}"
  logInfo m!"Numbered theorem audit passed for {expected.size} distinct declarations {audit.axioms}"

-- 1.1.1   Stationary measures on the interval
#check IntervalCheck.stationary
-- 1.1.2   Independent letters and the entropy of a product
#check IntervalCheck.iid
-- 1.1.3   The pressure of distinct interval maps
#check AttractorCheck.interval
-- 1.1.4   Recognizing a common coordinate by periodic multipliers
#check IntervalCheck.periodic_equivalences
-- 1.2.1   Real multipliers, curves and real homotheties
#check RealMultipliers.OpenFamily.real_multipliers
-- 1.2.2   Stationary measures in the three planar cases
#check DomainCheck.stationary
-- 1.2.3   Holomorphic attractors and optimization over projections
#check AttractorCheck.plane
-- 1.2.4   A free system with seven maps and only two vertical digits
#check CutOverlaps.Seven.seven
-- 1.3.1   Invariant quotients and the dimensions of fibres
#check SimilarityCheck.spanning
-- 1.3.2   Quotients depending on a common state
#check CompatibilityCheck.compatible
-- 1.3.3   The loss from using a fixed subspace
#check CompatibilityCheck.bounds
-- 1.3.4   The sharp weak second-moment threshold
#check CompatibilityCheck.quarter
-- 1.4.1   Measures and attractors with full spherical span
#check ConformalCheck.full
-- 1.4.2   Counting restrictions to the smallest generalized sphere
#check ConformalCheck.intrinsic
-- 1.4.3   Low orders under a block approximation of spelling costs
#check ConformalCheck.low_order
-- 1.4.4   Prefix codes and low orders at a common exterior fixed point
#check ConformalCheck.exterior
-- 2.1.1   Equivalence at the cut and ergodicity of every power
#check MobiusOverlaps.Cuts.Process.mutual_cut
-- 2.2.1   One exceptional set at each end, uniform in word length
#check CutOverlaps.two_ends
-- 2.2.2   Resampling on a single typical set
#check CutOverlaps.Slots.Typical.resample
-- 2.4.1   When the ambient space gives the correct answer
#check CutOverlaps.Dictionary.MetricCode.Ambient.normal
-- 2.4.2   The ambient formula at zero rotation entropy rate
#check CutOverlaps.Dictionary.MetricCode.Ambient.zero_rotations
-- 2.5.1   A hidden common state with every finite word allowed
#check CutOverlaps.History.Junction.Opposite.result
-- 2.6.1   Testing the cut after changing finitely many letters
#check CutOverlaps.History.Junction.Editing.transfer
-- 2.6.2   The affine span of a conditional support
#check CutOverlaps.History.Junction.Span.conditional_span
-- 2.6.3   Fixed-time rates and rates at returns
#check CutOverlaps.History.Junction.Scheme.entropy_rates
-- 2.7.1   The conditional law of a bridge of prescribed length
#check CutOverlaps.History.Junction.Rotor.Probe.stationary
-- 2.7.2   The tail of a compact group extension
#check CutOverlaps.History.Junction.Rotor.bridge_tail
-- 2.7.3   Several gaps in one comparison
#check CutOverlaps.History.Junction.Rotor.Gaps.uniform
-- 2.7.4   Prescribing rotations in a bridge
#check CutOverlaps.History.Junction.Rotor.TwoEnds.targets
-- 2.8.1   Rotation estimates when some words are forbidden
#check CutOverlaps.History.Junction.Whirl.stationary_rotations
-- 2.10.1   A single restriction for many directions
#check CutOverlaps.History.Junction.Delete.deletion
-- 2.11.1   Exchanges from a stationary endpoint
#check CutOverlaps.History.Junction.Exchange.backward
-- 2.12.1   Testing a point with the original connecting words
#check CutOverlaps.History.Junction.Mission.packets
-- 2.14.1   Orbits of subspaces for finitely many states
#check CutOverlaps.History.Junction.Cost.orbit
-- 2.15.1   Attainment of the integer bound and the density at the cut
#check BoundaryCheck.strict
-- 2.15.2   Equality of rates forces agreement on exact relations
#check CutOverlaps.History.Junction.Cost.Sharp.of_widths
-- 2.15.3   A criterion using intersections of sets of pasts
#check CutOverlaps.History.Junction.Cost.Sharp.Intersection.rigid
-- 2.15.4   A record with full support and zero additional entropy rate
#check CutOverlaps.History.Tail.Record.build
-- 3.1.1   The derivative obstruction in a common similarity coordinate
#check CutOverlaps.Line.Obstruction.fixed_point
-- 3.2.1   Fixed points and linearization on a plane domain
#check CutOverlaps.DiskExamples.coordinate
-- 3.2.2   Why a common fixed point must be excluded
#check CutOverlaps.DiskExamples.example_on_disk
-- 3.5.1   The entropy cost of exponential accuracy on the interval
#check CutOverlaps.History.Reporting.interval
-- 3.6.1   Doubly exponential accuracy and the projective case
#check CutOverlaps.History.Reporting.plane
-- 3.7.1   A summable estimate for refinement at remote scales
#check CutOverlaps.History.Cube.line_tree
-- 3.8.1   Local disk actions from interval comparisons
#check CutOverlaps.History.Upper.from_interval
-- 3.9.1   Local disk actions in the presence of a nonreal multiplier
#check HolomorphicOverlaps.DomainSystem.prescribed
-- 3.10.1   Counting edges in a graph on four disks
#check CutOverlaps.Canopy.graph
-- 3.10.2   Bounding the combined mass of two couplings
#check CutOverlaps.Canopy.copies
-- 3.11.1   Two histories with a separate threshold at each chosen step
#check CutOverlaps.Tandem.Table.tube
-- 4.2.1   From collision probabilities to loss of label entropy
#check DistinctPressure.CollisionSum.entropy_le_of_product_collision
-- 4.2.2   Detecting several discrepancies by independent insertions
#check CutOverlaps.Tandem.Table.many_tube
-- 4.3.1   Independent spaces of infinitesimal coordinate changes
#check CutOverlaps.History.Markers.real_markers
-- 4.4.1   Recovering the inner map of an interval composition
#check CutOverlaps.Recover.transfer
-- 4.5.1   From reverse tests to a point observation on the interval
#check CutOverlaps.Chime.transfer
-- 4.6.1   A random change of scale at small entropy cost
#check CutOverlaps.History.Switch.change_of_scale
-- 4.6.2   Entropy growth under independent addition
#check CutOverlaps.GateGrowth.General.random_laws
-- 4.9.1   The remaining entropy at fine scales on the interval
#check CutOverlaps.History.Ordinary.tail
-- 4.10.1   Information visible at exponential accuracy
#check CutOverlaps.History.Trial.base_label
-- 4.11.1   Combining the estimates at three ranges of resolution
#check CutOverlaps.History.Trial.original_splice
-- 4.13.1   Free selection at polynomial cost on the projective line
#check CutOverlaps.PlaceSelect.Pencil.real_selection
-- 4.13.2   Simultaneous matrix bounds at several absolute values
#check CutOverlaps.PlaceSelect.Pencil.simultaneous
-- 4.14.1   Two independent samples conditional on one report
#check CutOverlaps.History.Posterior.Template.sandwich
-- 4.14.2   An entropy estimate for shorter intervening words
#check CutOverlaps.History.Posterior.Range.labels
-- 5.1.1   The free case of the holomorphic set formula
#check CutOverlaps.History.Sets.free_system
-- 5.2.1   Dimension in the complex projective case
#check CutOverlaps.History.Sets.distinct_map_pressure
-- 5.2.2   Weighted selection for complex projective maps
#check CutOverlaps.PlaceSelect.Corridor.allowed
-- 5.2.3   A finite test for a nonreal multiplier
#check CutOverlaps.Connector.positive
-- 5.2.4   Choosing the test words at the same length
#check CutOverlaps.Connector.prescribed
-- 5.2.5   Preserving a nonreal multiplier at the original word length
#check CutOverlaps.PlaceSelect.Projective.original_chart
-- 5.3.1   Collisions with independent insertions in the plane
#check CutOverlaps.History.Sets.Shield.Plan.guard
-- 5.4.1   Recovering an inner holomorphic map
#check CutOverlaps.History.Disks.Reading.reverse
-- 5.5.1   From a sequence of words to a point in the holomorphic case
#check CutOverlaps.History.Sets.Scan.Sampled.actual
-- 5.7.1   The remaining entropy at fine scales in the holomorphic case
#check CutOverlaps.History.Sets.Scan.Sampled.applied
-- 6.1.1   Zariski density of positive words and of the attractor
#check CutOverlaps.Lorentz.OpenFamily.dense_representation
-- 6.2.1   Entropy growth in the full derivative
#check CutOverlaps.Lorentz.Pulse.derivative_law
-- 6.2.2   Exceptional cells for derivative measurements
#check CutOverlaps.Lorentz.Pulse.derivative_law
-- 6.3.1   The measure formula for a stationary source
#check CutOverlaps.Lorentz.Core.full_measure
-- 6.3.2   A finite set of directions for testing coefficients
#check CutOverlaps.Lorentz.Scope.table
-- 6.3.3   An information bound at exponential accuracy
#check CutOverlaps.Lorentz.Survey.precision
-- 6.3.4   Localizing every difference with a single prefix
#check CutOverlaps.Lorentz.Survey.localization
-- 6.4.1   One free code for products of all lengths
#check CutOverlaps.Lorentz.OpenFamily.all_lengths
-- 6.4.2   A quotient estimate using partial flags
#check CutOverlaps.PlaceSelect.Slopes.quotient
-- 6.4.3   Avoiding a polynomial zero set at prescribed lengths
#check CutOverlaps.PlaceSelect.Flags.Escape.code_escape
-- A.1   A polynomial kernel concentrated near the identity
#check CutOverlaps.Dictionary.MetricCode.Glow.polynomial_noise
-- A.2   Smoothing after a bounded number of products
#check CutOverlaps.Dictionary.MetricCode.Appendix.smoothing
-- A.3   Linear speed of orthogonal representations
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.local_bound
-- A.4   Uniform mean square for matrix coefficients
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.local_energy
-- A.5   Smoothing with bounded displacement
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.compact
-- A.6   Tests at every polynomial resolution
#check CutOverlaps.Dictionary.MetricCode.Resolution.polynomial
-- 1.3.3   Moments
#check CutOverlaps.History.Junction.Touch.moment
-- 1.3.3   Sharpness
#check CutOverlaps.History.Junction.Sharp.optimal
-- 1.3.4   Critical examples
#check CutOverlaps.History.Junction.SimInput.critical
-- 2.1.1   Exterior
#check MobiusOverlaps.Cuts.Process.finite_energy
-- 2.1.1   Powers
#check MobiusOverlaps.Cuts.Process.ergodic_power
-- 2.8.1   Subgroups
#check CutOverlaps.Dictionary.MetricCode.CompactTurn.kernel_le_differences
-- 2.15.1   Attainment
#check CutOverlaps.History.Junction.Border.attain_vanishing
-- 2.15.2   All moments
#check CutOverlaps.History.Junction.Cost.Sharp.of_all_orders
-- 2.15.3   Every state
#check CutOverlaps.History.Junction.Cost.Sharp.Intersection.rigid_all
-- 3.7.1   Plane
#check CutOverlaps.History.Cube.plane_tree
-- 3.7.1   Curve
#check CutOverlaps.History.Cube.curve_tree
-- 3.10.1   Additive bound
#check CutOverlaps.Canopy.graph_additive
-- 3.10.2   Additive bound
#check CutOverlaps.Canopy.copies_additive
-- 3.11.1   Plane
#check CutOverlaps.Tandem.Table.plane
-- 3.11.1   Table selection
#check CutOverlaps.Tandem.interval_of_gap
-- 4.2.2   Large lengths
#check CutOverlaps.Rows.many
-- A.2   Lie algebra
#check CutOverlaps.Dictionary.MetricCode.Infinitesimal.identities
-- A.2   Bounded noise
#check CutOverlaps.Dictionary.MetricCode.Resolution.compact
-- A.3   Tangent lift
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.lift
-- A.3   Differential
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.derivative_bound
-- A.3   Graph motion
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.compatible
-- A.3   Chart
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.chart
-- A.3   Chord length
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.arc_formula
-- A.3   Envelope
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.envelope
-- A.3   Large dimensions
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.eventually_exact
-- A.3   Connected case
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.linear
-- A.3   Discrete center
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.lipschitz
-- A.3   Real polynomial proof
#check CutOverlaps.Dictionary.MetricCode.Resolution.lipschitz
-- A.4   Trace estimate
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.energy
-- A.4   Correlation
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.correlation
-- A.4   Two densities
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.test_bound
-- A.5   Cone cost
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.power_price
-- A.5   Window
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.sharp
-- A.5   Normalizer
#check CutOverlaps.Dictionary.MetricCode.LinearSpeed.normalizer
-- A.5   Alternative proof
#check CutOverlaps.Dictionary.MetricCode.Resolution.compact
