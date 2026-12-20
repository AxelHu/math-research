import TangentChains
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
    if (`TangentChains).isPrefixOf mod then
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
  unless moduleCount == 93 do throwError "unexpected count {moduleCount}"
  logInfo m!"AXIOM_AUDIT_PASS {moduleCount} modules / {declarationCount} declarations / {proofCount} proof constants, {audited.axioms}"

#print axioms TangentChains.cover_iff_size
#print axioms TangentChains.summable_cover_iff_size
#print axioms TangentChains.law_coverage
#print axioms TangentChains.family_coverage
#print axioms TangentChains.pivot
#print axioms TangentChains.infinite_core_limit
#print axioms TangentChains.summable_core_limit
#print axioms TangentChains.summable_branch_iff
#print axioms TangentChains.norm_of_pointwise
#print axioms TangentChains.variation_in_face
#print axioms TangentChains.stable_regions
#print axioms TangentChains.stable_coverage
#print axioms TangentChains.face_gauge
#print axioms TangentChains.witness_of_unstable
#print axioms TangentChains.ConeHyp.separating_family
#print axioms TangentChains.linearMass_eval
#print axioms TangentChains.Tests.gap
#print axioms TangentChains.Tests.branch_best
#print axioms TangentChains.Tests.branch_size
#print axioms TangentChains.Tests.injective
#print axioms TangentChains.Tests.model_formula
#print axioms TangentChains.instability_example
#print axioms TangentChains.stable_iff_one_order
#print axioms TangentChains.stable_iff_all
#print axioms TangentChains.stable_iff_sizes
#print axioms TangentChains.unstable_by_contacts
#print axioms TangentChains.Marked.marked_unique
#print axioms TangentChains.Marked.two_steps
#print axioms TangentChains.Marked.rank_obstruction
#print axioms TangentChains.Marked.marked_rank_obstruction
#print axioms TangentChains.Marked.support_strict
#print axioms TangentChains.Marked.supporting
#print axioms TangentChains.Marked.contact
#print axioms TangentChains.Marked.Projection.zero_set
#print axioms TangentChains.Marked.Projection.contacts
#print axioms TangentChains.Marked.Projection.unstable
#print axioms TangentChains.Marked.Projection.test_failure
#print axioms TangentChains.Marked.Projection.example_model
#print axioms TangentChains.Marked.compact_rows
#print axioms TangentChains.Marked.marked_defect
#print axioms TangentChains.Marked.positive_rows
#print axioms TangentChains.Marked.cone_hyp
#print axioms TangentChains.Marked.lift_image
#print axioms TangentChains.Marked.full_span
#print axioms TangentChains.Marked.dimension
#print axioms TangentChains.Marked.realized_section
#print axioms TangentChains.Marked.actual_rank
#print axioms TangentChains.Marked.lifted_unstable
#print axioms TangentChains.Marked.lifted_example
#print axioms TangentChains.Marked.ball_normal
#print axioms TangentChains.Marked.first_variation
#print axioms TangentChains.Marked.unique_support
#print axioms TangentChains.Marked.nonsmooth_iff
#print axioms TangentChains.Marked.raw_iff
#print axioms TangentChains.Marked.rotated_iff
#print axioms TangentChains.Marked.aux_dimension
#print axioms TangentChains.Marked.soc_iff
#print axioms TangentChains.Elimination.one_step
#print axioms TangentChains.Elimination.subspace
#print axioms TangentChains.margin_of_halfspace
#print axioms TangentChains.compact_cover
#print axioms TangentChains.ConeHyp.inward
#print axioms TangentChains.ConeHyp.margin_of_contact
#print axioms TangentChains.ConeHyp.margin_regular
#print axioms TangentChains.ConeHyp.domination_regular
#print axioms TangentChains.DominationFor.relative
#print axioms TangentChains.DominationFor.stable
#print axioms TangentChains.DominationFor.eventual
#print axioms TangentChains.PositiveCover.to_active
#print axioms TangentChains.Marked.section_cone
#print axioms TangentChains.Marked.section_smooth
#print axioms TangentChains.Marked.section_positive
#print axioms TangentChains.Marked.section_cover
#print axioms TangentChains.Marked.axis_margin
#print axioms TangentChains.Marked.lifted_margin
#print axioms TangentChains.Marked.lifted_domination
#print axioms TangentChains.Marked.domination_iff
#print axioms TangentChains.Marked.stable_iff
#print axioms TangentChains.Marked.formula_length
#print axioms TangentChains.Marked.all_covered_iff
#print axioms TangentChains.Marked.all_bounded_iff
#print axioms TangentChains.same_limit
#print axioms TangentChains.agreeing_subsequence
#print axioms TangentChains.finite_agreement
#print axioms TangentChains.relative_agreement
#print axioms TangentChains.margin_iff_agreement
#print axioms TangentChains.model_margin
#print axioms TangentChains.domination_margin
#print axioms TangentChains.comb_exists
#print axioms TangentChains.Comb.gap
#print axioms TangentChains.Comb.card_one
#print axioms TangentChains.Comb.covered
#print axioms TangentChains.Comb.injective_law
#print axioms TangentChains.Comb.model_formula
#print axioms TangentChains.Comb.prefix_bound_of_margin
#print axioms TangentChains.Comb.margin_dominates
#print axioms TangentChains.AntichainCores.card_one
#print axioms TangentChains.domination_example
#print axioms TangentChains.domination_iff_all
#print axioms TangentChains.domination_iff_covered
#print axioms TangentChains.domination_iff_thin
#print axioms TangentChains.Marked.all_margins_iff
#print axioms TangentChains.Marked.covered_margins_iff
#print axioms TangentChains.Marked.thin_margins_iff
#print axioms TangentChains.Marked.antichain_formula_length
#print axioms TangentChains.Reduction.minimal_cover
#print axioms TangentChains.Reduction.positive_pivots
#print axioms TangentChains.Reduction.Columns.rank
#print axioms TangentChains.Reduction.spanning_contact
#print axioms TangentChains.Reduction.live_cover
#print axioms TangentChains.Reduction.zero_dimension
#print axioms TangentChains.Reduction.domination_sublist
#print axioms TangentChains.Reduction.domination_cutoff
#print axioms TangentChains.Reduction.multiplier
#print axioms TangentChains.Reduction.support_average
#print axioms TangentChains.Reduction.perturbations
#print axioms TangentChains.Reduction.lift_contacts
#print axioms TangentChains.Reduction.supporting_limit
#print axioms TangentChains.Reduction.ContactLimit.lower
#print axioms TangentChains.Reduction.unstable_iff_contact
#print axioms TangentChains.Reduction.ContactLimit.unbounded
#print axioms TangentChains.Reduction.adjoin_rank
#print axioms TangentChains.Reduction.drop_index
#print axioms TangentChains.Reduction.stable_sublist
#print axioms TangentChains.Reduction.stable_cutoff
#print axioms TangentChains.Reduction.domination_universal
#print axioms TangentChains.Reduction.stable_universal
#print axioms TangentChains.Reduction.domination_dimension
#print axioms TangentChains.Reduction.stable_dimension
#print axioms TangentChains.Reduction.margin_dimension
#print axioms TangentChains.Reduction.covered_dimension
#print axioms TangentChains.Sections.mem_contacts
#print axioms TangentChains.Sections.closure_face
#print axioms TangentChains.Sections.test_maximum
#print axioms TangentChains.Sections.test_instability
#print axioms TangentChains.Sections.closed_of_stable
#print axioms TangentChains.Sections.bounded_of_domination
#print axioms TangentChains.Sections.select_section
#print axioms TangentChains.Sections.unstable_section
#print axioms TangentChains.Sections.stable_iff_closed
#print axioms TangentChains.Sections.no_lower_of_ratio
#print axioms TangentChains.Sections.lift_average
#print axioms TangentChains.Sections.unit_point
#print axioms TangentChains.Sections.unit_support
#print axioms TangentChains.Sections.unbounded_section
#print axioms TangentChains.Sections.domination_iff_bounded
