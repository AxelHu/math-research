import PencilComponents
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/pencil-components/Audit.lean
CollectAxioms traverses types and proof terms, including imported dependencies.
The separate leanchecker --fresh command replays declarations in a clean kernel.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut k := 0
  let mut ts := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`PencilComponents).isPrefixOf mod then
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
      m := m+1
      k := k+n
      ts := ts+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 13 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms PencilComponents.Cubic.Model.satisfies
#print axioms PencilComponents.Cubic.Model.expand
#print axioms PencilComponents.Cubic.Model.dimension
#print axioms PencilComponents.Cubic.Relations.universal
#print axioms PencilComponents.Cubic.normalCoordinates
#print axioms PencilComponents.Cubic.length_eight
#print axioms PencilComponents.Cubic.expansion
#print axioms PencilComponents.Cubic.square_zero_iff
#print axioms PencilComponents.Cubic.coefficientIdeal_eq
#print axioms PencilComponents.Cubic.square_length
#print axioms PencilComponents.forms_strict
#print axioms PencilComponents.translate
#print axioms PencilComponents.chord
#print axioms PencilComponents.tangent_gap
#print axioms PencilComponents.interior_chord
#print axioms PencilComponents.interior_smaller
#print axioms PencilComponents.largest
#print axioms PencilComponents.four_ternary_cubics
#print axioms PencilComponents.entry_pos
#print axioms PencilComponents.total
#print axioms PencilComponents.hilbert_length
#print axioms PencilComponents.examples
