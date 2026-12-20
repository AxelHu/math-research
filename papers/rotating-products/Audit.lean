import RotatingProducts
import Lean.Util.CollectAxioms

/-! Audit all local declarations, including generated constants. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut decls := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`RotatingProducts).isPrefixOf mod then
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
  unless modules == 39 do throwError "unexpected count: {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {decls} declarations / {proofs} proof constants {audit.axioms}"

#print axioms RotatingProducts.contract
#print axioms RotatingProducts.Witness.isolate
#print axioms RotatingProducts.Witness.step
#print axioms RotatingProducts.Comparison.entries
#print axioms RotatingProducts.exterior_product
#print axioms RotatingProducts.exterior_pivot
#print axioms RotatingProducts.Chart.inverse_matrix
#print axioms RotatingProducts.Chart.matrix_inverse
#print axioms RotatingProducts.Chart.normalized
#print axioms RotatingProducts.compare_bases
#print axioms RotatingProducts.quotient
#print axioms RotatingProducts.uniform_quotient

#print axioms PivotCharts.factor_all
#print axioms PivotCharts.factorial_chart
#print axioms PivotCharts.unit_chart
#print axioms PivotCharts.diagonal_size
#print axioms PivotCharts.size_comparison
#print axioms PivotCharts.Cut.transfer
#print axioms PivotCharts.profile_quotient
#print axioms PivotCharts.intrinsic_quotient

#print axioms GuardTaylor.Below.leading
#print axioms GuardTaylor.translate_degree
#print axioms GuardTaylor.degree_obstruction
#print axioms GuardTaylor.determinant_factor
#print axioms GuardTaylor.Certificate.order_bound
#print axioms GuardTaylor.state_leading
#print axioms GuardTaylor.least_coefficient
#print axioms GuardTaylor.selected_recurrence
#print axioms GuardTaylor.multiplication_nonzero
#print axioms GuardTaylor.BasisData.degree
#print axioms GuardTaylor.selected_coordinate
#print axioms GuardTaylor.first_difference

#print axioms ExteriorConverse.full_flag
#print axioms ExteriorConverse.upgrade
