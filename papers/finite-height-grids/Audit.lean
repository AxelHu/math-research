import FiniteHeightGrids
import Lean.Util.CollectAxioms

/-! Independent audit of all definitions and proofs, including
generated declarations. Run after building FiniteHeightGrids. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`FiniteHeightGrids).isPrefixOf mod then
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
  unless modules == 25 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms FiniteHeightGrids.contact_rows
#print axioms FiniteHeightGrids.cost_stable
#print axioms FiniteHeightGrids.split_gain
#print axioms FiniteHeightGrids.cost_equal
#print axioms FiniteHeightGrids.improving_split
#print axioms FiniteHeightGrids.replacement_count
#print axioms FiniteHeightGrids.column_split
#print axioms FiniteHeightGrids.shared_split
#print axioms FiniteHeightGrids.winner_positive
#print axioms FiniteHeightGrids.fill_cost
#print axioms FiniteHeightGrids.fill_gain
#print axioms FiniteHeightGrids.strict_column
#print axioms FiniteHeightGrids.factors_closed
#print axioms FiniteHeightGrids.body_compact
#print axioms FiniteHeightGrids.compress
#print axioms FiniteHeightGrids.recover
#print axioms FiniteHeightGrids.attained
#print axioms FiniteHeightGrids.optimum_strict
#print axioms FiniteHeightGrids.quotient_attained
#print axioms FiniteHeightGrids.shared_attained
#print axioms FiniteHeightGrids.shared_quotient
#print axioms FiniteHeightGrids.shared_strict
#print axioms FiniteHeightGrids.direct_eq
#print axioms FiniteHeightGrids.finite_columns
#print axioms FiniteHeightGrids.finite_shared
