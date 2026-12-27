import Endpoint
import Stability
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Audit the three additions to the supplementary proofs of Section 7. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut allCount := 0
  let mut allProofs := 0
  for mod in #[`Retention, `Endpoint, `Stability] do
    let some index := env.getModuleIdx? mod | throwError "missing module {mod}"
    let data := env.header.moduleData[index.toNat]!
    let mut proofs := 0
    for name in data.constNames do
      let some ci := env.checked.get.find? name | throwError "missing declaration {name}"
      if ci.isUnsafe then throwError "unsafe declaration {name}"
      if ci.isPartial then
        let .str parent "_unsafe_rec" := name | throwError "partial declaration {name}"
        let some (.defnInfo body) := env.checked.get.find? parent |
          throwError "missing total parent of {name}"
        unless body.safety == .safe do throwError "non-total {parent}"
      else
        for dep in ci.getUsedConstantsAsSet do
          if let .str _ "_unsafe_rec" := dep then
            throwError "{name} uses compiler auxiliary {dep}"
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

/-- Trace the type and value dependencies of the public entry points. -/
private def checkRoute (env : Environment) (goal : Name) (other : Array Name) (required : Array Name) : Elab.Command.CommandElabM Unit := do
  let (_, st) := ((CollectAxioms.collect goal).run env).run {}
  for name in required do
    unless st.visited.contains name do throwError "{goal} misses {name}"
  for mod in other do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for name in env.header.moduleData[idx.toNat]!.constNames do
      if st.visited.contains name then throwError "{goal} uses {name} from {mod}"
  logInfo m!"ROUTE_PASS {goal} uses {required.size} required steps and excludes {other}"

run_cmd do
  let env ← getEnv
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.strict_extension
    #[`Endpoint, `Centre, `Stability, `OneStatePair.LengthCriterion]
    #[`CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.positive_rows,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.usable_portion,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.deletion_lt_one,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.portion_lower,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.portion_witness,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.robust]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.endpoint_fails
    #[`Centre, `Stability]
    #[`CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.diverges,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.proper,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.eligible,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.extra_in_row,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.below_endpoint,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.affordable,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.mass_eq]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.nominal_stable
    #[`Endpoint, `Retention]
    #[`CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.stability,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.mean_length,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.perturbation,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.first_error,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.second_error,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.identified,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.minimum,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.runner]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.product_stable
    #[`Endpoint, `Retention]
    #[`CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.stability,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.wide_mass,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.perturbation,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.first_error,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.second_error,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.identified,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.minimum,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.runner]

#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.portion_witness
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.portion_witness
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.portion_lower
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.portion_lower
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.deletion_lt_one
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.deletion_lt_one
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.forced_self
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.forced_self
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.erase_all
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.erase_all
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.usable_portion
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.usable_portion
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.positive_rows
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.positive_rows
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.strict_extension
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.strict_extension
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.total
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.total
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.admissible
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.admissible
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.diverges
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.diverges
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.measurable_extra
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.measurable_extra
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.extra_mass
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.extra_mass
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.extra_in_row
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.extra_in_row
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.measurable_deletion
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.measurable_deletion
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.affordable
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.affordable
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.below_endpoint
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.below_endpoint
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.proper
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.proper
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.eligible
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.eligible
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.endpoint_fails
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.endpoint_fails
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.first_error
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.first_error
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.second_error
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.second_error
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.price_error
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.price_error
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.stability
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.stability
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.nominal_stable
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.nominal_stable
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.product_stable
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.product_stable
