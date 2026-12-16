import SidonSextics
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/sidon-sextics/Audit.lean
Only SidonSextics and its submodules are local in this closure.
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
    if (`SidonSextics).isPrefixOf mod then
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
      if (`SidonSextics).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 10 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms SidonSextics.Coeff.bounds
#print axioms SidonSextics.Coeff.derivative_gap
#print axioms SidonSextics.Coeff.collision_jacobian
#print axioms SidonSextics.cubic_field
#print axioms SidonSextics.critical_pair
#print axioms SidonSextics.pair_sums
#print axioms SidonSextics.jacobian_equal
#print axioms SidonSextics.jacobian_distinct
#print axioms SidonSextics.third_linear
#print axioms SidonSextics.sixth_linear
#print axioms SidonSextics.no_real_zero
#print axioms SidonSextics.principal_minor
#print axioms SidonSextics.recover_point
#print axioms SidonSextics.two_points
#print axioms SidonSextics.recover_secant
#print axioms SidonSextics.Witness.slopes
#print axioms SidonSextics.Witness.line_witness
#print axioms SidonSextics.one_class
#print axioms SidonSextics.good_progressions
#print axioms SidonSextics.sextic_degree
#print axioms SidonSextics.sextic_tail
#print axioms SidonSextics.from_witness
