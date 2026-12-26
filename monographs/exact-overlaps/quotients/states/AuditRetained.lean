import Retained
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check the quotient supplement and its extension to countable states. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut allCount := 0
  let mut allProofs := 0
  for mod in #[`Quotients, `Retained] do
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

#check CutOverlaps.History.Junction.Witness.erase_cost
#print axioms CutOverlaps.History.Junction.Witness.erase_cost
#check CutOverlaps.History.Junction.Witness.transfer
#print axioms CutOverlaps.History.Junction.Witness.transfer
#check CutOverlaps.History.Junction.Witness.price
#print axioms CutOverlaps.History.Junction.Witness.price
#check CutOverlaps.History.Junction.Witness.uniform
#print axioms CutOverlaps.History.Junction.Witness.uniform
#check CutOverlaps.History.Junction.Witness.extract
#print axioms CutOverlaps.History.Junction.Witness.extract
#check CutOverlaps.History.Junction.Witness.height_strict
#print axioms CutOverlaps.History.Junction.Witness.height_strict
#check CutOverlaps.History.Junction.Witness.occurs_ae
#print axioms CutOverlaps.History.Junction.Witness.occurs_ae
#check CutOverlaps.History.Junction.Witness.matching
#print axioms CutOverlaps.History.Junction.Witness.matching
#check CutOverlaps.History.Junction.Witness.sparse_lower
#print axioms CutOverlaps.History.Junction.Witness.sparse_lower
#check CutOverlaps.History.Junction.Witness.robust
#print axioms CutOverlaps.History.Junction.Witness.robust
#check CutOverlaps.History.Junction.Witness.countable
#print axioms CutOverlaps.History.Junction.Witness.countable
#check CutOverlaps.History.Junction.Witness.cost_upper
#print axioms CutOverlaps.History.Junction.Witness.cost_upper
#check CutOverlaps.History.Junction.Witness.free_bound
#print axioms CutOverlaps.History.Junction.Witness.free_bound
#check CutOverlaps.History.Junction.Witness.by_spelling
#print axioms CutOverlaps.History.Junction.Witness.by_spelling
#check CutOverlaps.History.Junction.Witness.block_cost
#print axioms CutOverlaps.History.Junction.Witness.block_cost
#check CutOverlaps.History.Junction.Witness.blocks
#print axioms CutOverlaps.History.Junction.Witness.blocks
#check CutOverlaps.History.Junction.Witness.upper_free
#print axioms CutOverlaps.History.Junction.Witness.upper_free
#check CutOverlaps.History.Junction.Witness.uniform_lower
#print axioms CutOverlaps.History.Junction.Witness.uniform_lower
#check CutOverlaps.History.Junction.Witness.diagonal
#print axioms CutOverlaps.History.Junction.Witness.diagonal
#check CutOverlaps.History.Junction.Witness.submod_cost
#print axioms CutOverlaps.History.Junction.Witness.submod_cost
#check CutOverlaps.History.Junction.Witness.tends
#print axioms CutOverlaps.History.Junction.Witness.tends
#check CutOverlaps.History.Junction.Witness.submod_value
#print axioms CutOverlaps.History.Junction.Witness.submod_value
#check CutOverlaps.History.Junction.Witness.ends_gap
#print axioms CutOverlaps.History.Junction.Witness.ends_gap
#check CutOverlaps.History.Junction.Witness.trapping
#print axioms CutOverlaps.History.Junction.Witness.trapping
#check CutOverlaps.History.Junction.Witness.finite
#print axioms CutOverlaps.History.Junction.Witness.finite
#check CutOverlaps.History.Junction.Witness.compress
#print axioms CutOverlaps.History.Junction.Witness.compress
#check CutOverlaps.History.Junction.Witness.scan
#print axioms CutOverlaps.History.Junction.Witness.scan
#check CutOverlaps.History.Junction.Witness.locked
#print axioms CutOverlaps.History.Junction.Witness.locked
#check CutOverlaps.History.Junction.Witness.double_bound
#print axioms CutOverlaps.History.Junction.Witness.double_bound
#check CutOverlaps.History.Junction.Witness.avoid
#print axioms CutOverlaps.History.Junction.Witness.avoid
#check CutOverlaps.History.Junction.Witness.upper
#print axioms CutOverlaps.History.Junction.Witness.upper
#check CutOverlaps.History.Junction.Witness.later
#print axioms CutOverlaps.History.Junction.Witness.later
#check CutOverlaps.History.Junction.Witness.second_one
#print axioms CutOverlaps.History.Junction.Witness.second_one
#check CutOverlaps.History.Junction.Witness.certificate
#print axioms CutOverlaps.History.Junction.Witness.certificate
#check CutOverlaps.History.Junction.Witness.real_family
#print axioms CutOverlaps.History.Junction.Witness.real_family
#check CutOverlaps.History.Junction.Witness.original
#print axioms CutOverlaps.History.Junction.Witness.original
