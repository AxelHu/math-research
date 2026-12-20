import SliceOscillations.Extrema
import Lean.Util.CollectAxioms

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut count := 0
  let mut proof := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`SliceOscillations.Extrema.UpperEnvelope,
        `SliceOscillations.Extrema.Excess,
        `SliceOscillations.Extrema.TailOrder,
        `SliceOscillations.Extrema.BlockMath,
        `SliceOscillations.Extrema.Crossing,
        `SliceOscillations.Extrema.TestBounds,
        `SliceOscillations.Extrema.CompareTarget,
        `SliceOscillations.Extrema.Lower,
        `SliceOscillations.Extrema.Upper,
        `SliceOscillations.Extrema.Range,
        `SliceOscillations.Extrema.Ramp,
        `SliceOscillations.Extrema.Intersections,
        `SliceOscillations.Extrema.AngularEvents,
        `SliceOscillations.Extrema.Margins,
        `SliceOscillations.Extrema.HighWindows,
        `SliceOscillations.Extrema.HighRange,
        `SliceOscillations.Extrema.SumTest,
        `SliceOscillations.Extrema.Compensation,
        `SliceOscillations.Extrema.PaidBounds,
        `SliceOscillations.Extrema.Defect,
        `SliceOscillations.Extrema.Rigidity,
        `SliceOscillations.Extrema.Simultaneous,
        `SliceOscillations.Extrema.Single,
        `SliceOscillations.Extrema.PairTests,
        `SliceOscillations.Extrema.PairReadout,
        `SliceOscillations.Extrema.Main,
        `SliceOscillations.Extrema].contains mod then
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
  unless m == 27 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants; {audit.axioms}"
