import SharpRemainder
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/sharp-remainder/Audit.lean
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
    if (`SharpRemainder).isPrefixOf mod then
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
  unless m == 30 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms SharpRemainder.Law.State.sharp
#print axioms SharpRemainder.Law.State.mass_rate
#print axioms SharpRemainder.Law.State.log_summable
#print axioms SharpRemainder.lower
#print axioms SharpRemainder.MomentTransfer.pair_gap
#print axioms SharpRemainder.MomentTransfer.transfer_mass_lt
#print axioms SharpRemainder.GapExit.strong_model
#print axioms SharpRemainder.KnotBound.chord_lower
#print axioms SharpRemainder.KnotBound.reciprocal_bound
#print axioms SharpRemainder.PhaseChoice.Data.switches
#print axioms SharpRemainder.PhaseChoice.extra_switch
