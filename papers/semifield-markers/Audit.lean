import SemifieldMarkers
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/semifield-markers/Audit.lean
Only SemifieldMarkers and its submodules are local in this closure.
CollectAxioms traverses types and proof terms, including imported dependencies.
The separate leanchecker --fresh command replays declarations in a clean kernel.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut k := 0
  let mut ts := 0
  let mut own := 0
  let mut ownTs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SemifieldMarkers).isPrefixOf mod then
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
      logInfo m!"module: {mod} constants: {n} proof constants: {t}"
      m := m+1
      k := k+n
      ts := ts+t
      if (`SemifieldMarkers).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 35 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms SemifieldMarkers.vanishes_at_origin
#print axioms SemifieldMarkers.anisotropic_prime
#print axioms SemifieldMarkers.totalDegree_power
#print axioms SemifieldMarkers.cancel_numerator
#print axioms SemifieldMarkers.Diagonal.rotate
#print axioms SemifieldMarkers.Diagonal.eliminate
#print axioms SemifieldMarkers.diagonal_lower
#print axioms SemifieldMarkers.masked_diagonal
#print axioms SemifieldMarkers.polar
#print axioms SemifieldMarkers.matched_step
#print axioms SemifieldMarkers.Sharp.sharp_every_even
#print axioms SemifieldMarkers.midpoint_exists_unique
#print axioms SemifieldMarkers.midpoint_scale
#print axioms SemifieldMarkers.matched_step_iff
#print axioms SemifieldMarkers.low_difference_unique
#print axioms SemifieldMarkers.Progressions.arithmetic_slices
#print axioms SemifieldMarkers.Progressions.center_separation
#print axioms SemifieldMarkers.Progressions.no_progressions_card
#print axioms SemifieldMarkers.Progressions.progression_count_local
#print axioms SemifieldMarkers.Progressions.linear_transitive
#print axioms SemifieldMarkers.Progressions.pullback_degree
#print axioms SemifieldMarkers.Progressions.step_fiber_total
#print axioms SemifieldMarkers.Progressions.sumSurvEquiv
#print axioms SemifieldMarkers.Progressions.progression_count
#print axioms SemifieldMarkers.Progressions.allMarks_budget
#print axioms SemifieldMarkers.Progressions.allMarks_ev
#print axioms SemifieldMarkers.Progressions.marked_monomial_gf
#print axioms SemifieldMarkers.Progressions.line_marked_count
#print axioms SemifieldMarkers.Progressions.sum_line_marked_count
#print axioms SemifieldMarkers.FiniteGeometry.lineEquiv
#print axioms SemifieldMarkers.FiniteGeometry.upper_centre_scale
#print axioms SemifieldMarkers.FiniteGeometry.matching_pair
#print axioms SemifieldMarkers.FiniteGeometry.sendDiff_injective
#print axioms SemifieldMarkers.FiniteGeometry.sendCentre_bijective
#print axioms SemifieldMarkers.FiniteGeometry.finite_graph_bound_of_density
#print axioms SemifieldMarkers.FourierMixing.raw_inversion
#print axioms SemifieldMarkers.FourierMixing.raw_parseval
#print axioms SemifieldMarkers.FourierMixing.moment_pair_expansion
#print axioms SemifieldMarkers.FourierMixing.abs_mixing_of_few_bad_pairs
#print axioms SemifieldMarkers.FiniteGeometry.goodFullEquiv
#print axioms SemifieldMarkers.FiniteGeometry.density_equivalence_full
#print axioms SemifieldMarkers.FiniteGeometry.finite_graph_bound_of_pair_correlations
#print axioms SemifieldMarkers.Progressions.digitPoly_strict_first
#print axioms SemifieldMarkers.Progressions.progression_cap_exponential
#print axioms SemifieldMarkers.Progressions.progression_cap_p_power
#print axioms SemifieldMarkers.CorrelationTools.roots_count
#print axioms SemifieldMarkers.CorrelationTools.rational_bad_count
#print axioms SemifieldMarkers.CorrelationTools.affine_char_zero
#print axioms SemifieldMarkers.MovementEnds.through_range
#print axioms SemifieldMarkers.MovementEnds.vanishes_on_inverse_ranges
#print axioms SemifieldMarkers.MovementEnds.rectangle_obstruction
#print axioms SemifieldMarkers.MovementEnds.bad_pair_bound_from_two_centres
#print axioms SemifieldMarkers.PencilDegrees.pencil_prime
#print axioms SemifieldMarkers.PencilDegrees.cramer_eval
#print axioms SemifieldMarkers.PencilDegrees.clear_compose_degree
#print axioms SemifieldMarkers.PencilDegrees.clear_compose_eval
#print axioms SemifieldMarkers.PencilDegrees.clear_homogeneous_cancellation
#print axioms SemifieldMarkers.PositiveLoss.epsilon_bound
#print axioms SemifieldMarkers.PositiveLoss.manuscript_eventually_positive
#print axioms SemifieldMarkers.SquareMovement.zero_of_all_evaluations
#print axioms SemifieldMarkers.SquareMovement.crossing_polynomial_eq
#print axioms SemifieldMarkers.SquareMovement.square_homogeneous_movement
#print axioms SemifieldMarkers.SquareMovement.square_matrix_movement
#print axioms SemifieldMarkers.SquareMovement.line_degree_and_top
#print axioms SemifieldMarkers.SquareMovement.affine_motion_from_top
#print axioms SemifieldMarkers.SquareMovement.top_nonzero
#print axioms SemifieldMarkers.SquareMovement.square_affine_movement
#print axioms SemifieldMarkers.FiniteDifferences.diff_natDegree
#print axioms SemifieldMarkers.FiniteDifferences.shift_square
#print axioms SemifieldMarkers.FiniteDifferences.linear_average_zero
#print axioms SemifieldMarkers.FiniteDifferences.polynomial_average_le
#print axioms SemifieldMarkers.FiniteDifferences.multiv_polynomial_sum_le
#print axioms SemifieldMarkers.FiniteDifferences.diffLoss_le_rpow
#print axioms SemifieldMarkers.RectangularPencil.low_minor_forces_constant
#print axioms SemifieldMarkers.RectangularPencil.projectedMinor_has_point
#print axioms SemifieldMarkers.RectangularPencil.minor_cross_identity
#print axioms SemifieldMarkers.RectangularPencil.rectangular_constant
#print axioms SemifieldMarkers.RectangularPencil.rectangular_movement
#print axioms SemifieldMarkers.ElementaryEndgame.eventually_positive_generic
#print axioms SemifieldMarkers.ElementaryEndgame.eps_power
#print axioms SemifieldMarkers.ElementaryEndgame.uniform_diffLoss
#print axioms SemifieldMarkers.SquareMovement.affine_direction_witness
#print axioms SemifieldMarkers.SquareMovement.affine_bad_partners
#print axioms SemifieldMarkers.TraceCharacter.coordinates_of_character
#print axioms SemifieldMarkers.TraceCharacter.actual_trace_surj
#print axioms SemifieldMarkers.TraceCharacter.trace_filter_character
#print axioms SemifieldMarkers.TraceCharacter.affinePullback_degree
#print axioms SemifieldMarkers.TraceCharacter.polynomial_pair_correlation
#print axioms SemifieldMarkers.FilterReduction.reduce_trace_filter
#print axioms SemifieldMarkers.PrimeChart.traceCoeffs_eval
#print axioms SemifieldMarkers.PrimeChart.traceOnPrimeChart_degree
#print axioms SemifieldMarkers.PrimeChart.traceOnPrimeChart_eval
#print axioms SemifieldMarkers.PencilMixing.nontrivial_character_bounds
#print axioms SemifieldMarkers.ElementaryEndgame.manuscript_elementary_eventually_positive
#print axioms SemifieldMarkers.GeometricPencils.fullCentre_affine
#print axioms SemifieldMarkers.GeometricPencils.geometry_linearCentre_moves
#print axioms SemifieldMarkers.GeometricPencils.geometry_square_covers
#print axioms SemifieldMarkers.GeometricPencils.highPencil_determinant
#print axioms SemifieldMarkers.GeometricPencils.lowPencil_determinant
#print axioms SemifieldMarkers.GeometricPencils.actual_pencil_solves
#print axioms SemifieldMarkers.GeometricPencils.actual_linear_pencil_compatibility
#print axioms SemifieldMarkers.GeometricPencils.actual_square_motion
#print axioms SemifieldMarkers.AffineCoordinates.affine_eval
#print axioms SemifieldMarkers.AffineCoordinates.exists_lastChart
#print axioms SemifieldMarkers.AffineCoordinates.actual_rectangular_motion
#print axioms SemifieldMarkers.GraphAssembly.original_trace_bounds
#print axioms SemifieldMarkers.GraphAssembly.common_preserved
#print axioms SemifieldMarkers.GraphAssembly.finite_square_original_filter
#print axioms SemifieldMarkers.GraphAssembly.finite_linear_original_filter
#print axioms SemifieldMarkers.GraphAssembly.eventually_scalarThreshold
#print axioms SemifieldMarkers.GraphAssembly.positive_at_threshold
#print axioms SemifieldMarkers.ThresholdExtras.eventually_movement_card
#print axioms SemifieldMarkers.GraphUniform.scalarThreshold_mono
#print axioms SemifieldMarkers.GraphUniform.eventually_ready
#print axioms SemifieldMarkers.GraphUniform.main_positive
#print axioms SemifieldMarkers.FixedBudget.fixed_density_bracket
#print axioms SemifieldMarkers.GraphProportion.graph_proportion_of_density
#print axioms SemifieldMarkers.GraphProportion.eventually_budgetReady
#print axioms SemifieldMarkers.GraphProportion.fixed_budget_proportion
#print axioms SemifieldMarkers.GraphUniform.main_finite_bound
#print axioms SemifieldMarkers.GraphUniform.main_fixed_budget
#print axioms SemifieldMarkers.GraphUniform.eventually_fixed_package
