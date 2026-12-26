import CutOverlaps
import Lean.Util.CollectAxioms

/-! Independent check of the entire library, including generated
declarations and proof dependencies imported from Mathlib and the project libraries. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut k := 0
  let mut ts := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`CutOverlaps).isPrefixOf mod then
      let mut n := 0
      let mut t := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => t := t+1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        n := n+1
      logInfo m!"module {mod} constants {n} proof constants {t}"
      m := m+1
      k := k+n
      ts := ts+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 3057 do throwError "unexpected module count {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants {audit.axioms}"
#print axioms CutOverlaps.rate_from_tests
#print axioms CutOverlaps.Slots.outside_blocks
#print axioms CutOverlaps.OutsideTests
#print axioms CutOverlaps.Challenge
#print axioms CutOverlaps.rate_transfer
#print axioms CutOverlaps.Components.Realized.unit_interval
#print axioms CutOverlaps.Components.Realized.plane
#print axioms CutOverlaps.Components.Realized.axis
#print axioms CutOverlaps.Components.Realized.equality
#print axioms CutOverlaps.Components.Realized.capped_information
#print axioms CutOverlaps.Components.Realized.hausdorff_dimension
#print axioms CutOverlaps.Components.Realized.plane_dimension
#print axioms CutOverlaps.Components.Realized.real_unit_dimension
#print axioms CutOverlaps.Components.Realized.unit_intrinsic
#print axioms CutOverlaps.Components.Realized.signal_rate
#print axioms CutOverlaps.Components.Realized.after_angles
#print axioms CutOverlaps.Components.Realized.after_real_angles
#print axioms CutOverlaps.Components.Realized.plane_angular
#print axioms CutOverlaps.Components.Realized.real_unit_angular
#print axioms CutOverlaps.Components.Realized.plane_rational
#print axioms CutOverlaps.Components.Realized.real_unit_rational
#print axioms CutOverlaps.Components.Realized.plane_algebraic
#print axioms CutOverlaps.Components.Realized.axis_algebraic
#print axioms CutOverlaps.Components.Realized.real_algebraic
#print axioms CutOverlaps.Components.Realized.real_unit_algebraic
#print axioms CutOverlaps.Lags.estimate
#print axioms CutOverlaps.Lags.sparse
#print axioms CutOverlaps.Lags.Draws.sparse
#print axioms CutOverlaps.Lags.quantitative
#print axioms CutOverlaps.Lags.delay
#print axioms CutOverlaps.Dictionary.independent
#print axioms CutOverlaps.Dictionary.universal
#print axioms CutOverlaps.Dictionary.rare
#print axioms CutOverlaps.Dictionary.Affine.sparse_entropy
#print axioms CutOverlaps.Dictionary.Cell.refined
#print axioms CutOverlaps.Dictionary.Grids.tail
#print axioms CutOverlaps.Dictionary.Panel.priced
#print axioms CutOverlaps.Dictionary.mixtures
#print axioms CutOverlaps.Dictionary.Posterior.test
#print axioms CutOverlaps.Dictionary.Affine.prior
#print axioms CutOverlaps.Dictionary.Affine.posterior_bound
#print axioms CutOverlaps.Dictionary.Similarity.rate_eq
#print axioms CutOverlaps.Dictionary.Affine.normalized
#print axioms CutOverlaps.Dictionary.Affine.upper
#print axioms CutOverlaps.Dictionary.Affine.endpoint
#print axioms CutOverlaps.Dictionary.Similarity.charged
#print axioms CutOverlaps.Dictionary.Similarity.from_resolution
#print axioms CutOverlaps.Dictionary.Cell.paid
#print axioms CutOverlaps.Dictionary.Dyadic.pointwise
#print axioms CutOverlaps.Dictionary.Dyadic.height
#print axioms CutOverlaps.Dictionary.Dyadic.entropy
#print axioms CutOverlaps.Dictionary.Similarity.ordinary
#print axioms CutOverlaps.Dictionary.Narrow.Bill.joint
#print axioms CutOverlaps.Dictionary.Narrow.split
#print axioms CutOverlaps.Dictionary.Narrow.halve
#print axioms CutOverlaps.Dictionary.Narrow.levels
#print axioms CutOverlaps.Dictionary.Narrow.adaptive
#print axioms CutOverlaps.Dictionary.Narrow.vector
#print axioms CutOverlaps.Dictionary.Narrow.allocate
#print axioms CutOverlaps.Dictionary.Narrow.root_cost
#print axioms CutOverlaps.Dictionary.Narrow.factor
#print axioms CutOverlaps.Dictionary.Narrow.local_tests
#print axioms CutOverlaps.Dictionary.Narrow.cumulative
#print axioms CutOverlaps.Dictionary.Narrow.table_entropy
#print axioms CutOverlaps.Dictionary.Narrow.adding
#print axioms CutOverlaps.Dictionary.Similarity.threshold
#print axioms CutOverlaps.Dictionary.Odds.price
#print axioms CutOverlaps.Dictionary.Odds.bound
#print axioms CutOverlaps.Dictionary.Odds.estimate
#print axioms CutOverlaps.Dictionary.Odds.total_tail
#print axioms CutOverlaps.Dictionary.Odds.integrated
#print axioms CutOverlaps.Dictionary.Odds.integrated_threshold
#print axioms CutOverlaps.Dictionary.Odds.scalar
#print axioms CutOverlaps.Dictionary.Odds.adding
#print axioms CutOverlaps.Dictionary.Similarity.euclidean
#print axioms CutOverlaps.Dictionary.Transfer.remote
#print axioms CutOverlaps.Dictionary.Transfer.path
#print axioms CutOverlaps.Dictionary.Transfer.together
#print axioms CutOverlaps.Dictionary.Transfer.Readers.pair
#print axioms CutOverlaps.Dictionary.Transfer.Board.at_grid
#print axioms CutOverlaps.Dictionary.Transfer.size
#print axioms CutOverlaps.Dictionary.Transfer.Board.posterior
#print axioms CutOverlaps.Dictionary.Predict.Rows.transfer
#print axioms CutOverlaps.Dictionary.Predict.Boxes.bound
#print axioms CutOverlaps.Dictionary.Reference.energy
#print axioms CutOverlaps.Dictionary.Reference.conditional
#print axioms CutOverlaps.Dictionary.Reference.recover
#print axioms CutOverlaps.Dictionary.Rectangle.average
#print axioms CutOverlaps.Dictionary.Frames.mean
#print axioms CutOverlaps.Dictionary.Frames.gated
#print axioms CutOverlaps.Dictionary.Frames.cheap_price
#print axioms CutOverlaps.Dictionary.Frames.total_price
#print axioms CutOverlaps.Dictionary.Kernel.posterior
#print axioms CutOverlaps.Dictionary.Kernel.expected
#print axioms CutOverlaps.Dictionary.View.board
#print axioms CutOverlaps.Dictionary.View.sampled
#print axioms CutOverlaps.Dictionary.View.transfer
#print axioms CutOverlaps.Dictionary.Shared.selected
#print axioms CutOverlaps.Dictionary.Shared.sparse_price
#print axioms CutOverlaps.Dictionary.View.retain
#print axioms CutOverlaps.Dictionary.View.resolution
#print axioms CutOverlaps.Dictionary.Kernel.pull_posterior
#print axioms CutOverlaps.Dictionary.Survey.posterior
#print axioms CutOverlaps.Dictionary.Series.reward
#print axioms CutOverlaps.Dictionary.Series.choose
#print axioms CutOverlaps.Dictionary.Sparse.frequent
#print axioms CutOverlaps.Dictionary.Similarity.from_sparse
#print axioms CutOverlaps.Dictionary.Layout.uniform
#print axioms CutOverlaps.Dictionary.Layout.ready
#print axioms CutOverlaps.Dictionary.Layout.single_end
#print axioms CutOverlaps.Dictionary.Accurate.bounds
#print axioms CutOverlaps.Dictionary.AbsoluteRare.sparse
#print axioms CutOverlaps.Dictionary.Similarity.absolute
#print axioms CutOverlaps.Dictionary.Natural.tube_sum
#print axioms CutOverlaps.Dictionary.Natural.point_limit
#print axioms CutOverlaps.Dictionary.Natural.mean_equation
#print axioms CutOverlaps.Dictionary.Natural.lower_rate
#print axioms CutOverlaps.Dictionary.Similarity.equality
#print axioms CutOverlaps.Dictionary.Packet.gaussian_bound
#print axioms CutOverlaps.Dictionary.Packet.char_product
#print axioms CutOverlaps.Dictionary.Packet.mass_bound
#print axioms CutOverlaps.Dictionary.Packet.entropy_lower
#print axioms CutOverlaps.Dictionary.Packet.scalar_price
#print axioms CutOverlaps.Dictionary.Packet.line_gain
#print axioms CutOverlaps.Dictionary.Packet.packet_add
#print axioms CutOverlaps.Dictionary.Packet.spectral
#print axioms CutOverlaps.Dictionary.Packet.aligned_leading
#print axioms CutOverlaps.Dictionary.Packet.dyadic_gain
#print axioms CutOverlaps.Dictionary.Packet.from_refinement
#print axioms CutOverlaps.Dictionary.Packet.perturb
#print axioms CutOverlaps.Dictionary.Packet.selection
#print axioms CutOverlaps.Dictionary.Packet.retain
#print axioms CutOverlaps.Dictionary.Packet.successful
#print axioms CutOverlaps.Dictionary.Packet.realised_gain
#print axioms CutOverlaps.Dictionary.Packet.local_pi
#print axioms CutOverlaps.Dictionary.Packet.mean_increment
#print axioms CutOverlaps.Dictionary.Packet.mean_current
#print axioms CutOverlaps.Dictionary.Packet.blocks_trace
#print axioms CutOverlaps.Dictionary.Packet.packet_income
#print axioms CutOverlaps.Dictionary.Packet.amplify
#print axioms CutOverlaps.Dictionary.Packet.at_grid
#print axioms CutOverlaps.Dictionary.Packet.long_gain
#print axioms CutOverlaps.Dictionary.Packet.diminishing
#print axioms CutOverlaps.Dictionary.Packet.pile_budget
#print axioms CutOverlaps.Dictionary.Packet.charged
#print axioms CutOverlaps.Dictionary.Packet.group_law
#print axioms CutOverlaps.Dictionary.Packet.equal_rates
#print axioms CutOverlaps.Dictionary.Packet.equal_price
#print axioms CutOverlaps.Dictionary.Packet.one_copy
#print axioms CutOverlaps.Dictionary.Packet.terminal_eq
#print axioms CutOverlaps.Dictionary.Packet.physical
#print axioms CutOverlaps.Dictionary.Frames.window
#print axioms CutOverlaps.Dictionary.History.charge
#print axioms CutOverlaps.Dictionary.History.exchange
#print axioms CutOverlaps.Dictionary.Frames.quoted_eq
#print axioms CutOverlaps.Dictionary.Frames.shifted_transfer
#print axioms CutOverlaps.Dictionary.Frames.boundary_total
#print axioms CutOverlaps.Dictionary.Frames.count_transfer
#print axioms CutOverlaps.Dictionary.Frames.due_bound
#print axioms CutOverlaps.Dictionary.Frames.mean_bound
#print axioms CutOverlaps.Dictionary.Frames.all_prices
#print axioms CutOverlaps.Dictionary.Layout.current.unique
#print axioms CutOverlaps.Dictionary.Layout.interior_iff
#print axioms CutOverlaps.Dictionary.Layout.residue
#print axioms CutOverlaps.Dictionary.Layout.current.due
#print axioms CutOverlaps.Dictionary.Layout.total_read
#print axioms CutOverlaps.Dictionary.Natural.gross_subadd
#print axioms CutOverlaps.Dictionary.Natural.exists_limit
#print axioms CutOverlaps.Dictionary.Natural.eventual_spread
#print axioms CutOverlaps.Dictionary.Ledger.exchange
#print axioms CutOverlaps.Dictionary.Tariff.estimate
#print axioms CutOverlaps.Dictionary.Frames.motion_budget
#print axioms CutOverlaps.Dictionary.Window.end_total
#print axioms CutOverlaps.Dictionary.Layout.end_ledger
#print axioms CutOverlaps.Dictionary.Layout.model_entropy
#print axioms CutOverlaps.Dictionary.Layout.announced_cost
#print axioms CutOverlaps.Dictionary.Layout.paid_step
#print axioms CutOverlaps.Dictionary.Layout.row_telescope
#print axioms CutOverlaps.Dictionary.Layout.spelling_budget
#print axioms CutOverlaps.Dictionary.Layout.paid_rows
#print axioms CutOverlaps.Dictionary.Layout.single_bound
#print axioms CutOverlaps.Dictionary.Layout.uniform_gain
#print axioms CutOverlaps.Dictionary.actual_gain
#print axioms CutOverlaps.Dictionary.gain_invoice
#print axioms CutOverlaps.Dictionary.gain_average

#print axioms CutOverlaps.Dictionary.SmallProjection.pointwise
#print axioms CutOverlaps.Dictionary.SmallProjection.absolute
#print axioms CutOverlaps.Dictionary.TrueShortfall.projection
#print axioms CutOverlaps.Dictionary.StationaryCut.finiteProfile.absolute
#print axioms CutOverlaps.Dictionary.Past.profile.absolute
#print axioms CutOverlaps.Dictionary.Past.marginal_transfer
#print axioms CutOverlaps.Dictionary.Past.projected_result
#print axioms CutOverlaps.Dictionary.Past.subcritical_absolute
#print axioms CutOverlaps.Dictionary.Past.finite_charts
#print axioms CutOverlaps.Dictionary.Past.invariant_tail
#print axioms CutOverlaps.Dictionary.Past.signed_result

#print axioms CutOverlaps.Dictionary.Past.Dynamic.common_floor
#print axioms CutOverlaps.Dictionary.Past.Dynamic.selected_floor
#print axioms CutOverlaps.Dictionary.Past.Dynamic.many_visits
#print axioms CutOverlaps.Dictionary.Past.Dynamic.profitable
#print axioms CutOverlaps.Dictionary.Past.Dynamic.net_tail
#print axioms CutOverlaps.Dictionary.Past.Dynamic.twoPrices.of_approximation
#print axioms CutOverlaps.Dictionary.Past.Dynamic.twoPrices.projected
#print axioms CutOverlaps.Dictionary.Past.Dynamic.twoPrices.result

#print axioms CutOverlaps.Dictionary.Past.Quotient.high_mass_bound
#print axioms CutOverlaps.Dictionary.Past.Quotient.low_tail
#print axioms CutOverlaps.Dictionary.Past.Quotient.nearby
#print axioms CutOverlaps.Dictionary.Past.Quotient.predecessors_decay
#print axioms CutOverlaps.Dictionary.Past.Quotient.exponential_box
#print axioms CutOverlaps.Dictionary.Past.Quotient.all_lengths
#print axioms CutOverlaps.Dictionary.Past.Quotient.image_projected
#print axioms CutOverlaps.Dictionary.Past.Quotient.image_result
#print axioms CutOverlaps.Dictionary.Past.Quotient.proper_result
#print axioms CutOverlaps.Line.straight
#print axioms CutOverlaps.Line.affine
#print axioms CutOverlaps.Line.independent_straight
#print axioms CutOverlaps.Line.no_angles
#print axioms CutOverlaps.Line.reduction
#print axioms CutOverlaps.Line.possible_failure
#print axioms CutOverlaps.Line.Frame.fixed_deviation
#print axioms CutOverlaps.Line.Frame.location
#print axioms CutOverlaps.Line.Frame.angle_price
#print axioms CutOverlaps.Line.Chart.no_angles
#print axioms CutOverlaps.Line.Interval.linearizer
#print axioms CutOverlaps.Line.Linearizer.affine_tail
#print axioms CutOverlaps.Line.Tests.straighten
#print axioms CutOverlaps.Line.periodic_iff
#print axioms CutOverlaps.Line.Chart.analytic_replacement
#print axioms CutOverlaps.Line.Tests.formula
#print axioms CutOverlaps.Line.Tests.no_angles
#print axioms CutOverlaps.Line.interval_target
#print axioms CutOverlaps.Line.Interval.independent
#print axioms CutOverlaps.Line.Interval.finiteAngles
#print axioms CutOverlaps.Line.Interval.swap_pair_iff
#print axioms CutOverlaps.Line.Period.coincidence_iff
#print axioms CutOverlaps.Line.Period.failure
#print axioms CutOverlaps.Step.Scalar.increments
#print axioms CutOverlaps.History.alternative
#print axioms CutOverlaps.Growth.Charted.graph_equality
#print axioms CutOverlaps.Line.Iid.vector
#print axioms CutOverlaps.Line.Iid.entropy
#print axioms CutOverlaps.Line.Iid.exponent_eq
#print axioms CutOverlaps.Line.Iid.unique
#print axioms CutOverlaps.Domain.stationary
#print axioms CutOverlaps.Step.Planar.increments
#print axioms CutOverlaps.History.nonreal_plane
#print axioms CutOverlaps.History.Sim.chart_formula
#print axioms CutOverlaps.Curve.source
#print axioms RealMultipliers.OpenFamily.real_multipliers
#print axioms CutOverlaps.Dictionary.MetricCode.general
#print axioms CutOverlaps.Dictionary.MetricCode.zero_rotation
#print axioms CutOverlaps.Dictionary.MetricCode.submodular_rate
#print axioms CutOverlaps.Dictionary.MetricCode.least_score
#print axioms CutOverlaps.Dictionary.MetricCode.packet_iff
#print axioms CutOverlaps.Dictionary.MetricCode.Report.normal_criterion
#print axioms CutOverlaps.Dictionary.MetricCode.Report.under_span
#print axioms CutOverlaps.Dictionary.MetricCode.dimension_two
#print axioms CutOverlaps.Dictionary.MetricCode.virtually_abelian
#print axioms CutOverlaps.History.Sets.IntervalCase.interval
#print axioms CutOverlaps.GateGrowth.nonprojective
#print axioms CutOverlaps.History.Posterior.short
#print axioms CutOverlaps.History.Posterior.Analytic.layers
#print axioms CutOverlaps.Places.closure
#print axioms CutOverlaps.PlaceSelect.select
#print axioms CutOverlaps.History.Disks.reverse
#print axioms CutOverlaps.History.Sets.scalar_data
#print axioms CutOverlaps.History.Sets.quotient_data
#print axioms CutOverlaps.History.Sets.distinct_map_pressure
#print axioms CutOverlaps.Seven.seven
#print axioms CutOverlaps.Seven.distinguish
#print axioms CutOverlaps.History.Cylinder.Window.posterior
#print axioms CutOverlaps.History.Sets.Shield.sampled
#print axioms CutOverlaps.History.Sets.Shield.Plan.actual
#print axioms CutOverlaps.History.Sets.free_system
#print axioms DistinctPressure.PacketGain.Stage.pay_atoms
#print axioms CutOverlaps.Dictionary.MetricCode.WordTurn.comparison
#print axioms CutOverlaps.Dictionary.MetricCode.WordTurn.span_minimum
#print axioms CutOverlaps.Dictionary.MetricCode.WordTurn.full_minimum
#print axioms CutOverlaps.Dictionary.MetricCode.spanning_formula
#print axioms CutOverlaps.Lorentz.Core.marker
#print axioms CutOverlaps.Lorentz.Core.full_measure
#print axioms CutOverlaps.Lorentz.Core.reduce_measure
#print axioms CutOverlaps.Lorentz.stationary_formula
#print axioms CutOverlaps.Lorentz.OpenFamily.full_dimension
#print axioms CutOverlaps.Lorentz.OpenFamily.intrinsic_dimension
#print axioms CutOverlaps.Lorentz.OpenFamily.all_lengths
#print axioms CutOverlaps.Lorentz.OpenFamily.affine_dense
#print axioms CutOverlaps.Lorentz.OpenFamily.quadric_dense
#print axioms CutOverlaps.Lorentz.OpenFamily.dense_representation
#print axioms CutOverlaps.Lorentz.Spectrum.independent_ls
#print axioms CutOverlaps.Lorentz.Spectrum.ls_of_quasi
#print axioms CutOverlaps.Lorentz.OpenFamily.exterior
#print axioms CutOverlaps.Lorentz.OpenFamily.common_fixed
#print axioms CutOverlaps.Lorentz.Exterior.Report.balanced_sets
#print axioms CutOverlaps.Lorentz.Exterior.Report.balanced_orders
#print axioms CutOverlaps.Lorentz.Spectrum.Prefix.System.balanced_variational
#print axioms CutOverlaps.History.Junction.SimInput.compatible
#print axioms CutOverlaps.History.Junction.SimInput.finite_states
#print axioms CutOverlaps.History.Junction.SimInput.connected_states
#print axioms CutOverlaps.History.Junction.SimInput.quarter
#print axioms CutOverlaps.History.Junction.SimInput.eventual_quarter
#print axioms CutOverlaps.History.Junction.Sharp.optimal
#print axioms CutOverlaps.History.Junction.Sharp.common_sequence
#print axioms CutOverlaps.History.Junction.Sharp.bounded_examples
#print axioms CutOverlaps.History.Junction.SimInput.critical
#print axioms CutOverlaps.History.Junction.Touch.moment
#print axioms CutOverlaps.History.Junction.Touch.endpoint
#print axioms CutOverlaps.History.Junction.Touch.bounded_of_energy
