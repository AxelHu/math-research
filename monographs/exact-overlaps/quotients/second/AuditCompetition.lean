import Delayed
import Lean.Util.CollectAxioms

/-! Verify every local declaration, including the imported supplement. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut allCount := 0
  let mut allProofs := 0
  for mod in #[`Quotients, `Competition, `Delayed] do
    let some index := env.getModuleIdx? mod | throwError "missing module {mod}"
    let data := env.header.moduleData[index.toNat]!
    let mut proofs := 0
    for name in data.constNames do
      let some ci := env.checked.get.find? name | throwError "missing declaration {name}"
      if ci.isUnsafe then throwError "unsafe declaration {name}"
      match ci with
      | .axiomInfo _ => throwError "extra axiom {name}"
      | .thmInfo _ => proofs := proofs + 1
      | _ => pure ()
      let (_, st) := ((CollectAxioms.collect name).run env).run audit
      audit := st
    unless proofs > 0 do throwError "no theorems in {mod}"
    modules := modules + 1
    allProofs := allProofs + proofs
    allCount := allCount + data.constNames.size
    logInfo m!"CHECKED {mod} {data.constNames.size} declarations / {proofs} proof constants"
  for a in audit.axioms do
    unless #[`propext, `Quot.sound, `Classical.choice].contains a do
      throwError "unexpected axiom {a}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {allCount} declarations / {allProofs} proof constants {audit.axioms}"

open CutOverlaps.Dictionary.MetricCode.Orient.Competition

#check pool_size
#print axioms pool_size
#check avoid
#print axioms avoid
#check second_scan
#print axioms second_scan
#check barrier_formula
#print axioms barrier_formula
#check second_limit
#print axioms second_limit
#check gap_iff
#print axioms gap_iff
#check difference_limit
#print axioms difference_limit
#check split_bound
#print axioms split_bound
#check robust
#print axioms robust
#check single_iff
#print axioms single_iff
#check certify
#print axioms certify
#check cutoff
#print axioms cutoff
#check barrier_rank
#print axioms barrier_rank
#check comparison
#print axioms comparison
#check Corners.first_list
#print axioms Corners.first_list
#check Corners.missed
#print axioms Corners.missed
#check Corners.always
#print axioms Corners.always
#check Delayed.all_prices
#print axioms Delayed.all_prices
#check Delayed.projected_dimension
#print axioms Delayed.projected_dimension
#check Delayed.never_equal
#print axioms Delayed.never_equal
#check Delayed.crossover
#print axioms Delayed.crossover
#check Delayed.late_switch
#print axioms Delayed.late_switch
#check Delayed.reference_dimension
#print axioms Delayed.reference_dimension
#check Delayed.indistinguishable
#print axioms Delayed.indistinguishable
#check Delayed.no_finite_prefix
#print axioms Delayed.no_finite_prefix
