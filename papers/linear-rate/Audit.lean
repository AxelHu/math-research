import LinearRate
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/linear-rate/Audit.lean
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
    if (`LinearRate).isPrefixOf mod then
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
  unless m == 39 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms LinearRate.midpoint_square
#print axioms LinearRate.charge_energy
#print axioms LinearRate.two_replacements
#print axioms LinearRate.local_cost_bound
#print axioms LinearRate.contraction
#print axioms LinearRate.uniform_crossing
#print axioms LinearRate.uniform_tail
#print axioms LinearRate.uniform_corrected_tail
#print axioms LinearRate.uniform_square_tail
#print axioms LinearRate.Strip.middle_step
#print axioms LinearRate.Strip.potential_exact
#print axioms LinearRate.Strip.sharp_order
#print axioms LinearRate.weighted_step
#print axioms LinearRate.endpoint_finite
#print axioms LinearRate.effective_formula
#print axioms LinearRate.weighted_support
#print axioms LinearRate.finite_charge_tangent
#print axioms LinearRate.small_contraction
#print axioms LinearRate.complementary_cost
#print axioms LinearRate.both_lines
#print axioms LinearRate.affine_bounds
#print axioms LinearRate.risk_three
#print axioms LinearRate.risk_four
#print axioms LinearRate.risk_five
#print axioms LinearRate.potential_internal
#print axioms LinearRate.internal_loss
#print axioms LinearRate.regular_contraction
#print axioms LinearRate.rank_two_small
#print axioms LinearRate.full_contraction
#print axioms LinearRate.full_shift
#print axioms LinearRate.full_current
#print axioms LinearRate.full_crossing
#print axioms LinearRate.precise_round
#print axioms LinearRate.precise_cutoff
#print axioms LinearRate.full_tail
#print axioms LinearRate.full_current_sum
#print axioms LinearRate.full_current_cutoff
#print axioms LinearRate.full_corrected_tail
#print axioms LinearRate.full_square_tail
#print axioms LinearRate.vanishing
#print axioms LinearRate.full_scaled
#print axioms LinearRate.full_limsup
