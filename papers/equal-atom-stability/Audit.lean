import AtomPerturbations
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/equal-atom-stability/Audit.lean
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
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`AtomPerturbations).isPrefixOf mod then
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
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 16 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms AtomPerturbations.esymm_of_gapMoments
#print axioms AtomPerturbations.gaps_of_moments
#print axioms AtomPerturbations.gapMoment_congr
#print axioms AtomPerturbations.Tail.ofSeq_power
#print axioms AtomPerturbations.Tail.ofSeq_total
#print axioms AtomPerturbations.Tail.size_le_mass
#print axioms AtomPerturbations.Tail.mass_nonneg
#print axioms AtomPerturbations.Tail.summable_power
#print axioms AtomPerturbations.Tail.power_of_equiv
#print axioms AtomPerturbations.Tail.Matches.moment_eq
#print axioms AtomPerturbations.Tail.peak_le_one
#print axioms AtomPerturbations.Tail.peak_lt_one
#print axioms AtomPerturbations.Tail.admits_of_bound
#print axioms AtomPerturbations.Tail.common_peak
#print axioms AtomPerturbations.Tail.summable_test
#print axioms AtomPerturbations.Tail.test_succ
#print axioms AtomPerturbations.Tail.test_eq
#print axioms AtomPerturbations.Tail.finite_fiber
#print axioms AtomPerturbations.Tail.multiplicity_eq_zero
#print axioms AtomPerturbations.Tail.test_limit
#print axioms AtomPerturbations.Tail.multiplicity_of_powers
#print axioms AtomPerturbations.Tail.equiv_of_powers
#print axioms AtomPerturbations.first_difference
#print axioms AtomPerturbations.Tail.matches_of_total_of_powers
#print axioms AtomPerturbations.Tail.matches_iff
#print axioms AtomPerturbations.Tail.first_power_difference
#print axioms AtomPerturbations.Shape.matches_iff_data
#print axioms AtomPerturbations.Shape.first_data_difference
#print axioms AtomPerturbations.Shape.matches_iff_boundary
#print axioms AtomPerturbations.Shape.first_boundary_difference
#print axioms AtomPerturbations.Shape.boundaryRows_injective
#print axioms AtomPerturbations.FirstDifference.readout
#print axioms AtomPerturbations.Rows.injective
#print axioms AtomPerturbations.Rows.separates_tail
#print axioms AtomPerturbations.Shape.first_rows_difference
#print axioms AtomPerturbations.Shape.gapProduct_eq
#print axioms AtomPerturbations.Shape.productRows_det
#print axioms AtomPerturbations.Shape.tripleTail_pos
#print axioms AtomPerturbations.Shape.tripleRows_product
#print axioms AtomPerturbations.Shape.tripleRows_determinants
#print axioms AtomPerturbations.Shape.triple_separation
#print axioms AtomPerturbations.Shape.boundary_separation
#print axioms AtomPerturbations.Tail.centered_identity
#print axioms AtomPerturbations.Tail.centered_summable
#print axioms AtomPerturbations.Tail.rigid_size
#print axioms AtomPerturbations.Tail.rigid_count
#print axioms AtomPerturbations.Tail.uniform_data
#print axioms AtomPerturbations.Tail.arbitrarily_many_atoms
#print axioms AtomPerturbations.Power.denominator_block
#print axioms AtomPerturbations.Power.weight_norm
#print axioms AtomPerturbations.Power.scalar_eq
#print axioms AtomPerturbations.Power.scalar_block
#print axioms AtomPerturbations.Power.scalar_ne_zero
#print axioms AtomPerturbations.Power.coefficients_of_solves
#print axioms AtomPerturbations.Power.existsUnique_solves
#print axioms AtomPerturbations.Power.coefficient_ne_zero
#print axioms AtomPerturbations.Power.low_injective
#print axioms AtomPerturbations.Power.leading_ne_zero
#print axioms AtomPerturbations.Power.boundary_test
#print axioms AtomPerturbations.Power.correction_pos
#print axioms AtomPerturbations.Power.cancellation_iff
