import MobiusOverlaps
import Lean.Util.CollectAxioms

/-! Independent check of the entire library, including generated
declarations and proof dependencies imported from Mathlib. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut k := 0
  let mut ts := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MobiusOverlaps).isPrefixOf mod then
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
      logInfo m!"module {mod} constants {n} proof constants {t}"
      m := m+1
      k := k+n
      ts := ts+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 77 do throwError "unexpected module count {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants {audit.axioms}"
#print axioms MobiusOverlaps.Normal.free
#print axioms MobiusOverlaps.Example.actual_dimension
#print axioms MobiusOverlaps.Small.plane_fibre
#print axioms MobiusOverlaps.Small.pressure_rate_iff
#print axioms MobiusOverlaps.Example.measure_gap
#print axioms MobiusOverlaps.Cuts.Process.transfer_events
#print axioms MobiusOverlaps.Cuts.Table.density_bound
#print axioms MobiusOverlaps.Cuts.Process.cut_information
#print axioms MobiusOverlaps.Cuts.Process.tail
#print axioms MobiusOverlaps.Cuts.Process.many_targets
#print axioms MobiusOverlaps.Cuts.Process.ergodic_power
#print axioms MobiusOverlaps.Cuts.Process.mutual_cut
#print axioms MobiusOverlaps.Cuts.Process.cut_information_iff
#print axioms MobiusOverlaps.Cuts.Process.finite_energy
