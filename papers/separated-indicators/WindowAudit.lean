import SeparatedIndicators.GeometricWindow
import Lean.Util.CollectAxioms

/-! Independent audit of all definitions and proofs, including
generated declarations. Run after building SeparatedIndicators.GeometricWindow. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SeparatedIndicators).isPrefixOf mod then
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
      modules := modules+1
      decls := decls+n
      proofs := proofs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless modules == 11 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms SeparatedIndicators.Window.conditional_fifth
#print axioms SeparatedIndicators.Window.gap_pattern
#print axioms SeparatedIndicators.Window.support_average
#print axioms SeparatedIndicators.Window.chance_joint
#print axioms SeparatedIndicators.Window.path_law
#print axioms SeparatedIndicators.Window.suffix_out
#print axioms SeparatedIndicators.Window.singleton_mean
#print axioms SeparatedIndicators.Window.gapped_mean
#print axioms SeparatedIndicators.Window.cap_bounds
#print axioms SeparatedIndicators.Window.cap_margin
#print axioms SeparatedIndicators.Window.phase_nonconstant
#print axioms SeparatedIndicators.Window.phase_seam
#print axioms SeparatedIndicators.Window.level_formula
#print axioms SeparatedIndicators.Window.multiplier_formula
#print axioms SeparatedIndicators.Window.shifted_peak
#print axioms SeparatedIndicators.Window.profile_step
#print axioms SeparatedIndicators.Window.even_sign
#print axioms SeparatedIndicators.Window.threshold_expansion
#print axioms SeparatedIndicators.Window.join_iff
#print axioms SeparatedIndicators.Window.join_expansion
#print axioms SeparatedIndicators.Window.load_single
#print axioms SeparatedIndicators.Window.load_gap
#print axioms SeparatedIndicators.Window.load_next
#print axioms SeparatedIndicators.Window.certificate
