import BinaryTransverse
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/binary-transverse/Audit.lean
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
    if (`BinaryTransverse).isPrefixOf mod then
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
  unless m == 6 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms BinaryTransverse.Local.scalar_and_det
#print axioms BinaryTransverse.Local.frobenius_shift
#print axioms BinaryTransverse.Local.normal_coefficient
#print axioms BinaryTransverse.Local.discriminant
#print axioms BinaryTransverse.compression
#print axioms BinaryTransverse.compression_of_independent
#print axioms BinaryTransverse.label_check
#print axioms BinaryTransverse.sum_check
#print axioms BinaryTransverse.sizes
#print axioms BinaryTransverse.exact_blocks
#print axioms BinaryTransverse.locate
#print axioms BinaryTransverse.first_forty
#print axioms BinaryTransverse.last_known
#print axioms BinaryTransverse.length_from_layers
#print axioms BinaryTransverse.eleven
