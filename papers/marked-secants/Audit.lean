import MarkedSecants
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/marked-secants/Audit.lean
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
    if (`MarkedSecants).isPrefixOf mod then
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
  unless m == 9 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms MarkedSecants.total_marks
#print axioms MarkedSecants.marked_intersection
#print axioms MarkedSecants.coefficient_relation
#print axioms MarkedSecants.primitive_class
#print axioms MarkedSecants.mark_factor
#print axioms MarkedSecants.mark_bound
#print axioms MarkedSecants.small_gcd
#print axioms MarkedSecants.period_cost
#print axioms MarkedSecants.distinct_marks
#print axioms MarkedSecants.norm_identity
#print axioms MarkedSecants.norm_positive
#print axioms MarkedSecants.omitted_sheet
#print axioms MarkedSecants.finite_pencils
#print axioms MarkedSecants.orderings_count
#print axioms MarkedSecants.one_other
#print axioms MarkedSecants.prescribed_pair
#print axioms MarkedSecants.slope_forced
#print axioms MarkedSecants.finite_ordered_pencils
#print axioms MarkedSecants.margin_top
#print axioms MarkedSecants.margin_next
#print axioms MarkedSecants.odd_plane
