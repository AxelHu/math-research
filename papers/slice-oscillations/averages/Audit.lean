import SliceOscillations.Averages
import Lean.Util.CollectAxioms

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut count := 0
  let mut proof := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`SliceOscillations.Averages.Shells,
        `SliceOscillations.Averages.Majorant,
        `SliceOscillations.Averages.Centred,
        `SliceOscillations.Averages.Cancellation,
        `SliceOscillations.Averages.Energy,
        `SliceOscillations.Averages.Tent,
        `SliceOscillations.Averages.Angular,
        `SliceOscillations.Averages.Projection,
        `SliceOscillations.Averages.Boxes,
        `SliceOscillations.Averages.Diffuse,
        `SliceOscillations.Averages.AveragedEnergy,
        `SliceOscillations.Averages.ProjectedBoxes,
        `SliceOscillations.Averages.Regularized,
        `SliceOscillations.Averages.Decay,
        `SliceOscillations.Averages.SignedImage,
        `SliceOscillations.Averages.ActualDensity,
        `SliceOscillations.Averages.FiniteKernel,
        `SliceOscillations.Averages.Windows,
        `SliceOscillations.Averages.CentralRun,
        `SliceOscillations.Averages.Displaced,
        `SliceOscillations.Averages.OffsetCount,
        `SliceOscillations.Averages.SampleLimit,
        `SliceOscillations.Averages.Offsets,
        `SliceOscillations.Averages.Intervals,
        `SliceOscillations.Averages.Disk,
        `SliceOscillations.Averages.Mesh,
        `SliceOscillations.Averages.Along,
        `SliceOscillations.Averages.Peaks,
        `SliceOscillations.Averages.Forward,
        `SliceOscillations.Averages.Envelope,
        `SliceOscillations.Averages.Maximal,
        `SliceOscillations.Averages.Transfer,
        `SliceOscillations.Averages].contains mod then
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
  unless m == 33 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants; {audit.axioms}"
