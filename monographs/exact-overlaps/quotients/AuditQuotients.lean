import Quotients
import Lean.Util.CollectAxioms

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut count := 0
  let mut proofs := 0
  let mut publicProofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod == `Quotients then
      modules := modules + 1
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "self-declared axiom {name}"
        | .thmInfo _ =>
          proofs := proofs+1
          if (`CutOverlaps.Dictionary.MetricCode.Orient).isPrefixOf name then
            publicProofs := publicProofs + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        count := count+1
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless modules == 1 && publicProofs > 75 do throwError "missing source module"
  logInfo m!"AXIOM_AUDIT_PASS {modules} module / {count} declarations / {proofs} proof constants {audit.axioms}"

open CutOverlaps.Dictionary.MetricCode.Orient

#check directions
#print axioms directions
#check Conclusions
#print axioms Conclusions
#check finite_select
#print axioms finite_select
#check selector
#print axioms selector
#check from_least
#print axioms from_least
#check rigidity
#print axioms rigidity
#check all_sources
#print axioms all_sources
#check finite_scan
#print axioms finite_scan
#check sparse_scan
#print axioms sparse_scan
#check menu_size
#print axioms menu_size
#check sparse_optimal
#print axioms sparse_optimal
#check gap
#print axioms gap
#check bracket
#print axioms bracket
#check trapping
#print axioms trapping
#check locking
#print axioms locking
#check Dyadic.infinitely_many
#print axioms Dyadic.infinitely_many
#check Dyadic.classification
#print axioms Dyadic.classification
#check Dyadic.witness
#print axioms Dyadic.witness
#check Dyadic.actual
#print axioms Dyadic.actual
#check Dyadic.nonuniform
#print axioms Dyadic.nonuniform
