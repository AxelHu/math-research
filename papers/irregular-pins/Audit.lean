import IrregularPins
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/irregular-pins/Audit.lean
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
    if (`IrregularPins).isPrefixOf mod then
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
  unless m == 55 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms IrregularPins.Persist.strict_persistent
#print axioms IrregularPins.strict_improvement
#print axioms IrregularPins.single_band
#print axioms IrregularPins.diagonal_surface
#print axioms IrregularPins.diagonal_noninteger
#print axioms SharpProfiles.optimum_formula
#print axioms SharpProfiles.sharp_lower
#print axioms SharpProfiles.T_upper
#print axioms IrregularPins.Surface.gain_pos
#print axioms IrregularPins.source_gain
#print axioms IrregularPins.pin_gain
#print axioms IrregularPins.Persist.rare_window
#print axioms IrregularPins.Persist.rank_le
#print axioms IrregularPins.Persist.Schedule.persistence
#print axioms IrregularPins.Persist.Geometry.provide
