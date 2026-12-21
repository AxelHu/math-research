import ExposureLength
import Lean.Util.CollectAxioms

/-! Audit every declaration in the library and collect its axioms
recursively through imported definitions and proof terms. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audited : CollectAxioms.State := {}
  let mut moduleCount := 0
  let mut declarationCount := 0
  let mut proofCount := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ExposureLength).isPrefixOf mod then
      let mut proofs := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => proofs := proofs + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audited
        audited := st
      logInfo m!"module {mod}, {data.constNames.size} declarations, {proofs} proof constants"
      moduleCount := moduleCount + 1
      declarationCount := declarationCount + data.constNames.size
      proofCount := proofCount + proofs
  for a in audited.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless moduleCount == 112 do throwError "unexpected count {moduleCount}"
  logInfo m!"AXIOM_AUDIT_PASS {moduleCount} modules / {declarationCount} declarations / {proofCount} proof constants, {audited.axioms}"

#print axioms TangentChains.Minorants.minimal_majorant
#print axioms TangentChains.Minorants.essential.forces
#print axioms TangentChains.Minorants.essential.weights_pos
#print axioms TangentChains.Minorants.essential.no_relation
#print axioms TangentChains.Minorants.essential.independent
#print axioms TangentChains.Minorants.positive_anchor
#print axioms TangentChains.Minorants.deficit_le
#print axioms TangentChains.Minorants.deficit_iff
#print axioms TangentChains.Minorants.ratio_outside
#print axioms TangentChains.Minorants.no_deficit_iff
#print axioms TangentChains.Minorants.deficit_dimension
#print axioms TangentChains.Minorants.reserve
#print axioms TangentChains.Minorants.budget_dim
#print axioms TangentChains.Minorants.controlled_le
#print axioms TangentChains.Minorants.inside_section
#print axioms TangentChains.Minorants.section_count
#print axioms TangentChains.Minorants.Minorant.normal
#print axioms TangentChains.Minorants.Minorant.controlled
#print axioms TangentChains.Minorants.one_choice
#print axioms TangentChains.Minorants.choose_rows
#print axioms TangentChains.Minorants.many_rows
#print axioms TangentChains.Minorants.raw_price
#print axioms TangentChains.Minorants.raw_positive
#print axioms TangentChains.Minorants.Rows.cover
#print axioms TangentChains.Minorants.Rows.complete
#print axioms TangentChains.Minorants.finite_delete

#print axioms TangentChains.Minorants.Minorant.cross_eq
#print axioms TangentChains.Minorants.Minorant.max_scale
#print axioms TangentChains.Minorants.greatest_minorant
#print axioms TangentChains.Minorants.simultaneous_delete
