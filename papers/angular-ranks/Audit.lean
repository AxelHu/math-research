import TerminalDensity
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/angular-ranks/Audit.lean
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
    if (`TerminalDensity).isPrefixOf mod then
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
  unless m == 34 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms TerminalDensity.Triad.centre
#print axioms TerminalDensity.Triad.from_start
#print axioms TerminalDensity.Triad.at_zero
#print axioms TerminalDensity.layer_bound
#print axioms TerminalDensity.Ranks.initial
#print axioms TerminalDensity.Ranks.Gap.bridge
#print axioms TerminalDensity.Ranks.doubled
#print axioms TerminalDensity.Ranks.Gap.coverage
#print axioms TerminalDensity.Ranks.first_occurrence
#print axioms TerminalDensity.Ranks.primary
#print axioms TerminalDensity.Ranks.signed
#print axioms TerminalDensity.Ranks.all_paid
#print axioms TerminalDensity.Ranks.terminal_ae
#print axioms TerminalDensity.Ranks.Tight.no_stop
#print axioms TerminalDensity.Ranks.Tight.rigid
#print axioms TerminalDensity.Ranks.Path.obstruction
#print axioms TerminalDensity.Ranks.Path.low_pin
#print axioms TerminalDensity.Ranks.Path.boundary
#print axioms TerminalDensity.Ranks.Path.equality_at
#print axioms TerminalDensity.Ranks.Path.critical_pair
#print axioms TerminalDensity.Ranks.Path.mass_source
#print axioms TerminalDensity.Ranks.Path.pin_early
#print axioms TerminalDensity.Ranks.Path.envelopes
#print axioms TerminalDensity.Ranks.equal_bounds
#print axioms TerminalDensity.Ranks.equal_rank
#print axioms TerminalDensity.Ranks.equal_test
#print axioms TerminalDensity.Ranks.Path.equal_shape
#print axioms TerminalDensity.Ranks.Path.high_source_excluded
#print axioms TerminalDensity.Row.fill
#print axioms TerminalDensity.ShortRow.local_fill
