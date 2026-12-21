import SliceWindows
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/slice-windows/Audit.lean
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
    if (`SliceWindows).isPrefixOf mod then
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
  unless m == 16 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms SliceWindows.monotone_minima_iff
#print axioms SliceWindows.admissible_iff_thin
#print axioms SliceWindows.fail_spaced_levels
#print axioms SliceWindows.band_to_all
#print axioms SliceWindows.bad_starts_le
#print axioms SliceWindows.Readout.Compatible.keybound
#print axioms SliceWindows.PosteriorFamily.maximal
#print axioms SliceWindows.ObservedJump.tail
#print axioms SliceWindows.Admissible.ae_uniform
#print axioms SliceWindows.ScalarTest.ae_triangle
#print axioms SliceWindows.ScalarReady.absolute
#print axioms SliceWindows.TestInput.monotone_schedule
#print axioms SliceWindows.TestInput.schedule
#print axioms SliceWindows.CostInput.adaptive
#print axioms SliceWindows.Observations.adaptive
