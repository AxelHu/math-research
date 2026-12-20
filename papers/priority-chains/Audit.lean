import PriorityChains
import Lean.Util.CollectAxioms

/-! Independent audit of all definitions and proofs, including
generated declarations. Run after building PriorityChains. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PriorityChains).isPrefixOf mod then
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
  unless modules == 16 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms PriorityChains.split_contribution
#print axioms PriorityChains.mass_split
#print axioms PriorityChains.charges.after
#print axioms PriorityChains.charges.of_after
#print axioms PriorityChains.recursive_budget
#print axioms PriorityChains.measurable_bound
#print axioms PriorityChains.gap_eq
#print axioms PriorityChains.exact_iff
#print axioms PriorityChains.ratio_eq_iff
#print axioms PriorityChains.uniform_iff
#print axioms PriorityChains.chain_product
#print axioms PriorityChains.increment_pair
#print axioms PriorityChains.increment_long
#print axioms PriorityChains.kernel_long
#print axioms PriorityChains.paths_eq
#print axioms PriorityChains.path_bound
#print axioms PriorityChains.baseline
#print axioms PriorityChains.triangular_sharp
