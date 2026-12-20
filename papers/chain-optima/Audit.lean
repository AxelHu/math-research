import ChainOptima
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
    if (`ChainOptima).isPrefixOf mod then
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
  unless moduleCount == 80 do throwError "unexpected count {moduleCount}"
  logInfo m!"AXIOM_AUDIT_PASS {moduleCount} modules / {declarationCount} declarations / {proofCount} proof constants, {audited.axioms}"

#print axioms ChainOptima.complete_exists
#print axioms ChainOptima.finite_attainment
#print axioms ChainOptima.gap_criterion
#print axioms ChainOptima.capture_criterion
#print axioms ChainOptima.AllFinite.cores
#print axioms ChainOptima.margin_iff
#print axioms ChainOptima.Margin.support
#print axioms ChainOptima.Margin.exterior_cost
#print axioms ChainOptima.Margin.exterior_defect
#print axioms ChainOptima.Margin.exterior_optima
#print axioms ChainOptima.DistanceGap.affine_exact
#print axioms ChainOptima.DistanceGap.threshold
#print axioms ChainOptima.cone_criterion
#print axioms ChainOptima.cone_margin
#print axioms ChainOptima.separated_fan
#print axioms ChainOptima.first_change_exists
#print axioms ChainOptima.FirstChange.initial
#print axioms ChainOptima.FirstChange.before
#print axioms ChainOptima.FirstChange.corner
#print axioms ChainOptima.FirstChange.corner_iff
#print axioms ChainOptima.FirstChange.beyond
#print axioms ChainOptima.FirstChange.unique
#print axioms ChainOptima.finite_atoms_iff_ordered
#print axioms ChainOptima.submeasure_criterion
#print axioms ChainOptima.continuous_criterion
#print axioms ChainOptima.finite_cores_at
#print axioms ChainOptima.sharp_gap
#print axioms ChainOptima.lex_exists_of_secondary
#print axioms ChainOptima.system_reduction
#print axioms ChainOptima.joint_subfamily
#print axioms ChainOptima.joint_pareto
#print axioms ChainOptima.simultaneous_chains
#print axioms ChainOptima.real_span_truncation
#print axioms ChainOptima.real_span_fan
#print axioms ChainOptima.chain_first_variation
#print axioms ChainOptima.chain_distance_fan

#print axioms ChainOptima.Obstruction.basis_independent
#print axioms ChainOptima.Obstruction.span_iff
#print axioms ChainOptima.Obstruction.span_gap
#print axioms ChainOptima.Obstruction.Realizes.mass
#print axioms ChainOptima.Obstruction.sample_unique
#print axioms ChainOptima.Obstruction.sample_card
#print axioms ChainOptima.Obstruction.unbounded
#print axioms ChainOptima.Obstruction.sample_distance
#print axioms ChainOptima.Obstruction.finite_contact
#print axioms ChainOptima.Obstruction.no_finite_menu
#print axioms ChainOptima.Obstruction.no_finite_formula
#print axioms ChainOptima.Obstruction.Four.full_independent
#print axioms ChainOptima.Obstruction.Four.slice_independent
#print axioms ChainOptima.Obstruction.Four.full_iff
#print axioms ChainOptima.Obstruction.Four.slice_iff
#print axioms ChainOptima.Obstruction.Four.full_optimum
#print axioms ChainOptima.Obstruction.Four.slice_optimum
#print axioms ChainOptima.Obstruction.Four.full_unbounded
#print axioms ChainOptima.Obstruction.Four.slice_failure
#print axioms ChainOptima.Positive.Family.formula_iff_list
#print axioms ChainOptima.Positive.Family.common_support
#print axioms ChainOptima.Positive.vanishes_three
#print axioms ChainOptima.Positive.four_profiles
#print axioms ChainOptima.Positive.finite_profiles
#print axioms ChainOptima.Positive.Family.anchored
#print axioms ChainOptima.Positive.Family.mass_lipschitz
#print axioms ChainOptima.Positive.Family.near
#print axioms ChainOptima.Positive.Family.bounded_region
#print axioms ChainOptima.Positive.Family.formula_cores
#print axioms ChainOptima.Positive.Family.three_iff
#print axioms ChainOptima.Positive.Family.plane_generators
#print axioms ChainOptima.Positive.Family.plane_margin
#print axioms ChainOptima.Positive.Family.plane_all
#print axioms ChainOptima.Positive.positiveSpan_closed
#print axioms ChainOptima.Positive.realization_eval
#print axioms ChainOptima.Positive.of_atom_span
#print axioms ChainOptima.Positive.span_covers
#print axioms ChainOptima.Positive.varying_failure
#print axioms ChainOptima.Positive.same_core
#print axioms ChainOptima.Positive.section_failure
#print axioms ChainOptima.Positive.universal_winner
#print axioms ChainOptima.Positive.tied_cores
#print axioms ChainOptima.Positive.ties_failure
