import SliceOscillations.Visits
import Lean.Util.CollectAxioms

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut count := 0
  let mut proof := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`SliceOscillations.Visits.LocalControl,
        `SliceOscillations.Visits.Targets,
        `SliceOscillations.Visits.CommonGap,
        `SliceOscillations.Visits.Counting,
        `SliceOscillations.Visits.ZeroBoxes,
        `SliceOscillations.Visits.PositiveFloor,
        `SliceOscillations.Visits.MovingVisits,
        `SliceOscillations.Visits.HighCounts,
        `SliceOscillations.Visits.Threshold,
        `SliceOscillations.Visits.LateRuns,
        `SliceOscillations.Visits.ZeroLimits,
        `SliceOscillations.Visits.Collapse,
        `SliceOscillations.Visits.Main,
        `SliceOscillations.Visits].contains mod then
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
      count := count+n
      proof := proof+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 14 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants; {audit.axioms}"
