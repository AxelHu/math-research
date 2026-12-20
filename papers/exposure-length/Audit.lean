import ExposureLength
import Lean.Util.CollectAxioms

/-! Audit every declaration in the library and collect its axioms
recursively through imported definitions and proof terms. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audited : CollectAxioms.State := {}
  let mut moduleCount := 0
  let mut declarationCount := 0
  let mut proofCount := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ExposureLength).isPrefixOf mod then
      let mut proofs := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => proofs := proofs + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audited
        audited := st
      logInfo m!"module {mod}, {data.constNames.size} declarations, {proofs} proof constants"
      moduleCount := moduleCount + 1
      declarationCount := declarationCount + data.constNames.size
      proofCount := proofCount + proofs
  for a in audited.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless moduleCount == 68 do throwError "unexpected count {moduleCount}"
  logInfo m!"AXIOM_AUDIT_PASS {moduleCount} modules / {declarationCount} declarations / {proofCount} proof constants, {audited.axioms}"

#print axioms TangentChains.Depth.dual_polar
#print axioms TangentChains.Depth.representatives
#print axioms TangentChains.Depth.projected_zero
#print axioms TangentChains.Depth.minimal_support
#print axioms TangentChains.Depth.strict_to_cone
#print axioms TangentChains.Depth.no_domination
#print axioms TangentChains.Depth.sign_on_face
#print axioms TangentChains.Depth.strict_to_face
#print axioms TangentChains.Depth.transfer_exposed
#print axioms TangentChains.Depth.strict_descent
#print axioms TangentChains.Depth.prepare
#print axioms TangentChains.Depth.closed_box
#print axioms TangentChains.Depth.graph_separate
#print axioms TangentChains.Depth.graph_bound
#print axioms TangentChains.Depth.ball_minimum
#print axioms TangentChains.Depth.norm_from_ball
#print axioms TangentChains.Depth.TiltData.support_bound
#print axioms TangentChains.Depth.TiltData.near_support
#print axioms TangentChains.Depth.TiltData.normal_eq
#print axioms TangentChains.Depth.TiltData.contact
#print axioms TangentChains.Depth.TiltData.unstable
#print axioms TangentChains.Depth.instability_of_ratio
#print axioms TangentChains.Depth.domination_iff_stable
#print axioms TangentChains.Depth.two_form_criterion
#print axioms TangentChains.Depth.bounded_iff_closed
#print axioms TangentChains.Depth.universal_margin_iff
#print axioms TangentChains.Depth.margins_iff_coverage
#print axioms TangentChains.Depth.margins_iff_sizes
#print axioms TangentChains.Depth.margins_iff_sections
#print axioms TangentChains.Depth.coverage_iff_sections
#print axioms TangentChains.Length.of_hyp
#print axioms TangentChains.Length.Region.convex
#print axioms TangentChains.Length.Region.inter
#print axioms TangentChains.Length.Region.restrict
#print axioms TangentChains.Length.Region.close
#print axioms TangentChains.Length.Region.separate
#print axioms TangentChains.Length.zero_axis
#print axioms TangentChains.Length.Region.axis_iff
#print axioms TangentChains.Length.into_radial
#print axioms TangentChains.Length.into_tangent
#print axioms TangentChains.Length.radial_region
#print axioms TangentChains.Length.tangent_region
#print axioms TangentChains.Length.radial_axis
#print axioms TangentChains.Length.tangent_axis
#print axioms TangentChains.Length.radial_nonneg
#print axioms TangentChains.Length.radial_restrict
#print axioms TangentChains.Length.nonneg_of_dense
#print axioms TangentChains.Length.cut_region
#print axioms TangentChains.Length.cut_closed
#print axioms TangentChains.Length.cut_axis
#print axioms TangentChains.Length.Steps.subset
#print axioms TangentChains.Length.Steps.inherit
#print axioms TangentChains.Length.Steps.closed
#print axioms TangentChains.Length.tangent_dual
#print axioms TangentChains.Length.tangent_of_normal
#print axioms TangentChains.Length.strict_axis_form
#print axioms TangentChains.Length.axis_of_controls
#print axioms TangentChains.Length.nonzero_of_dimension
#print axioms TangentChains.Length.normal_point
#print axioms TangentChains.Length.Stage.outside
#print axioms TangentChains.Length.Stage.vanish
#print axioms TangentChains.Length.Stage.next
#print axioms TangentChains.Length.Stage.positive_point
#print axioms TangentChains.Length.Stage.afford
#print axioms TangentChains.Length.Stage.exposing
#print axioms TangentChains.Length.Stage.advance
#print axioms TangentChains.Length.length_bound
#print axioms TangentChains.Length.defect_at_normal
#print axioms TangentChains.Length.defect_of_ratio
#print axioms TangentChains.Length.Steps.encode
#print axioms TangentChains.Length.Steps.positive
#print axioms TangentChains.Length.exists_nonnegative
#print axioms TangentChains.Length.mixed_point
#print axioms TangentChains.Length.residual_cut
#print axioms TangentChains.Length.tangent_ratio
#print axioms TangentChains.Length.fail_from_forms
#print axioms TangentChains.Length.Anchored.failure
#print axioms TangentChains.Length.Simultaneous.anchored
#print axioms TangentChains.Length.simultaneous_of_forms
#print axioms TangentChains.Length.DefectAt.simultaneous
#print axioms TangentChains.Length.missing_implies_failure
#print axioms TangentChains.Length.failure_iff_defect
#print axioms TangentChains.Length.length_criterion
#print axioms TangentChains.Length.first_length
#print axioms TangentChains.Length.thin_iff_no_defect
#print axioms TangentChains.Length.margins_iff_no_defect
#print axioms TangentChains.Length.local_cost
#print axioms TangentChains.Length.Anchored.defect
#print axioms TangentChains.Length.anchored_iff_defect
#print axioms TangentChains.Length.simultaneous_iff_defect
#print axioms TangentChains.Length.Anchored.cutoff
#print axioms TangentChains.Length.dense_of_no_defect
#print axioms TangentChains.Length.dense_of_two
#print axioms TangentChains.Length.transfer_at
#print axioms TangentChains.Length.prepare_at
#print axioms TangentChains.Length.StrictContacts.limit
#print axioms TangentChains.Length.contact_at
#print axioms TangentChains.Length.instability_at
#print axioms TangentChains.Length.dense_iff_stable
#print axioms TangentChains.Length.dense_cores_iff
#print axioms TangentChains.Length.stable_iff_no_defect
#print axioms TangentChains.Length.cores_iff_no_defect
#print axioms TangentChains.Length.finite_plane
#print axioms TangentChains.Length.in_plane
#print axioms TangentChains.Length.DefectAt.not_radial
#print axioms TangentChains.Length.plane_failure
#print axioms TangentChains.Length.radial_at_iff
#print axioms TangentChains.Length.radial_iff_cutoff
#print axioms TangentChains.Length.radial_iff_all
#print axioms TangentChains.Length.radial_iff_all_margins
#print axioms TangentChains.Difference.minus_region
#print axioms TangentChains.Difference.step_eq
#print axioms TangentChains.Difference.step_subset
#print axioms TangentChains.Difference.survives
#print axioms TangentChains.Difference.exposing_step
#print axioms TangentChains.Difference.descend_subset
#print axioms TangentChains.Difference.persist
#print axioms TangentChains.Difference.step_region
#print axioms TangentChains.Difference.descend_eq
#print axioms TangentChains.Difference.step_hyp
#print axioms TangentChains.Difference.encode
#print axioms TangentChains.Difference.shrink
#print axioms TangentChains.Difference.cost_upper
#print axioms TangentChains.Difference.separation_cost
#print axioms TangentChains.Difference.subcone_region
#print axioms TangentChains.Difference.subcone_closed
#print axioms TangentChains.Difference.normal_zeros
#print axioms TangentChains.Difference.realize
#print axioms TangentChains.Difference.RatioTest.failure
#print axioms TangentChains.Difference.ContactTest.failure
#print axioms TangentChains.Difference.original_face
#print axioms TangentChains.Difference.small_subcone
#print axioms TangentChains.Difference.SmallRatio.test
#print axioms TangentChains.Difference.SmallContact.test
#print axioms TangentChains.Difference.move_ratio
#print axioms TangentChains.Difference.ratio_test_of_failure
#print axioms TangentChains.Difference.nearby_of_limit
#print axioms TangentChains.Difference.contact_test_of_failure
#print axioms TangentChains.Difference.small_ratio_iff
#print axioms TangentChains.Difference.small_contact_iff
#print axioms TangentChains.Difference.ratio_iff
#print axioms TangentChains.Difference.contact_iff
#print axioms TangentChains.Difference.defect_iff_ratio
#print axioms TangentChains.Difference.contact_implies_ratio
#print axioms TangentChains.Difference.dense_iff_contact
#print axioms TangentChains.Difference.margin_iff
#print axioms TangentChains.Difference.cores_iff
#print axioms TangentChains.Difference.fixed_estimate
#print axioms TangentChains.Difference.fixed_pair
#print axioms TangentChains.Difference.terminal_steps
#print axioms TangentChains.Pair.cone
#print axioms TangentChains.Pair.split_eval
#print axioms TangentChains.Pair.left_pos
#print axioms TangentChains.Pair.right_pos
#print axioms TangentChains.Pair.dual_split
#print axioms TangentChains.Pair.left_face
#print axioms TangentChains.Pair.right_face
#print axioms TangentChains.Pair.left_maximum
#print axioms TangentChains.Pair.right_maximum
#print axioms TangentChains.Pair.left_norm
#print axioms TangentChains.Pair.right_norm
#print axioms TangentChains.Pair.first_norm
#print axioms TangentChains.Pair.second_norm
#print axioms TangentChains.Pair.domination_factors
#print axioms TangentChains.Pair.domination_one
#print axioms TangentChains.Pair.stable_factors
#print axioms TangentChains.Pair.take_one
#print axioms TangentChains.Pair.part_test
#print axioms TangentChains.Pair.choose_side
#print axioms TangentChains.Pair.left_part
#print axioms TangentChains.Pair.right_part
#print axioms TangentChains.Pair.choose_limit
#print axioms TangentChains.Pair.contact_side
#print axioms TangentChains.Pair.stable_small
#print axioms TangentChains.Pair.scale_ratio
#print axioms TangentChains.Pair.adjoin_max
#print axioms TangentChains.Pair.two_max
#print axioms TangentChains.Pair.two_zero
#print axioms TangentChains.Pair.drift_two
#print axioms TangentChains.Pair.three_face
#print axioms TangentChains.Pair.three_contact
#print axioms TangentChains.Pair.escape_three
#print axioms TangentChains.Pair.no_drift
#print axioms TangentChains.Pair.correct
#print axioms TangentChains.Pair.start_track
#print axioms TangentChains.Pair.allowed_left
#print axioms TangentChains.Pair.Track.advance
#print axioms TangentChains.Pair.Track.descend_fst
#print axioms TangentChains.Pair.no_escape
#print axioms TangentChains.Pair.project_contact
#print axioms TangentChains.Pair.stable_project
#print axioms TangentChains.Pair.poly_product
#print axioms TangentChains.Pair.poly_margin
#print axioms TangentChains.Pair.poly_domination
#print axioms TangentChains.Pair.poly_no_drift
#print axioms TangentChains.Pair.admissible_closed
#print axioms TangentChains.Pair.control_of_local
#print axioms TangentChains.Pair.local_of_control
#print axioms TangentChains.Pair.control_induction
#print axioms TangentChains.Pair.global_control
#print axioms TangentChains.Pair.no_drift_no_escape
#print axioms TangentChains.Pair.compact_units
#print axioms TangentChains.Pair.unit_separate
#print axioms TangentChains.Pair.strict_direction
#print axioms TangentChains.Pair.first_contact
#print axioms TangentChains.Pair.no_escape_poly
#print axioms TangentChains.Pair.nonpoly_escape
#print axioms TangentChains.Pair.nonpoly_drift
#print axioms TangentChains.Pair.flip_domination
#print axioms TangentChains.Pair.flip_norm
#print axioms TangentChains.Pair.flip_stable
#print axioms TangentChains.Pair.drift_iff
#print axioms TangentChains.Pair.escape_iff
#print axioms TangentChains.Pair.product_domination
#print axioms TangentChains.Pair.product_stability
