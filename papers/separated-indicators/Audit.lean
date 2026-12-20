import SeparatedIndicators
import Lean.Util.CollectAxioms

/-! Independent audit of all definitions and proofs, including
generated declarations. Run after building SeparatedIndicators. -/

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
  unless modules == 43 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms SeparatedIndicators.ordered_bound
#print axioms SeparatedIndicators.block_le
#print axioms SeparatedIndicators.block_strict
#print axioms SeparatedIndicators.criterion
#print axioms SeparatedIndicators.cutoff_iff
#print axioms SeparatedIndicators.safe_of_cutoff
#print axioms SeparatedIndicators.projected_upper
#print axioms SeparatedIndicators.projected_value
#print axioms SeparatedIndicators.tied_delta
#print axioms SeparatedIndicators.two_pool_loss
#print axioms SeparatedIndicators.mixture_sum
#print axioms SeparatedIndicators.marginal
#print axioms SeparatedIndicators.no_conflict
#print axioms SeparatedIndicators.support_bound
#print axioms SeparatedIndicators.hull_domination
#print axioms SeparatedIndicators.active_support
#print axioms SeparatedIndicators.expense_derivative
#print axioms SeparatedIndicators.controls_iff
