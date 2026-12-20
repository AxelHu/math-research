import SliceOscillations.Strips
import Lean.Util.CollectAxioms

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut count := 0
  let mut proof := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`SliceOscillations.Strips.Tail,
        `SliceOscillations.Strips.Scale,
        `SliceOscillations.Strips.Pigeon,
        `SliceOscillations.Strips.Children,
        `SliceOscillations.Strips.Coordinates,
        `SliceOscillations.Strips.Rows,
        `SliceOscillations.Strips.Heavy,
        `SliceOscillations.Strips.Fold,
        `SliceOscillations.Strips.RotationLaw,
        `SliceOscillations.Strips.Thin,
        `SliceOscillations.Strips.TwoSteps,
        `SliceOscillations.Strips.Six,
        `SliceOscillations.Strips.Separated,
        `SliceOscillations.Strips.Medium,
        `SliceOscillations.Strips.Matrix,
        `SliceOscillations.Strips.Exclusion,
        `SliceOscillations.Strips.Third,
        `SliceOscillations.Strips.Weights,
        `SliceOscillations.Strips.Transition,
        `SliceOscillations.Strips.Growth,
        `SliceOscillations.Strips.Sharp,
        `SliceOscillations.Strips.Rate,
        `SliceOscillations.Strips.Fibres,
        `SliceOscillations.Strips.Samples,
        `SliceOscillations.Strips.Records,
        `SliceOscillations.Strips.Lengths,
        `SliceOscillations.Strips.Local,
        `SliceOscillations.Strips.Scales,
        `SliceOscillations.Strips.Spacing,
        `SliceOscillations.Strips.Cover,
        `SliceOscillations.Strips.Main,
        `SliceOscillations.Strips].contains mod then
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
  unless m == 32 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants; {audit.axioms}"
