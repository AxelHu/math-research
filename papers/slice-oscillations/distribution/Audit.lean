import SliceOscillations.Distribution
import Lean.Util.CollectAxioms

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut count := 0
  let mut proof := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`SliceOscillations.Distribution.Returns,
        `SliceOscillations.Distribution.AverageBound,
        `SliceOscillations.Distribution.ErgodicMean,
        `SliceOscillations.Distribution.Empirical,
        `SliceOscillations.Distribution.Angles,
        `SliceOscillations.Distribution.CountLaw,
        `SliceOscillations.Distribution.LengthLaw,
        `SliceOscillations.Distribution.Statistics,
        `SliceOscillations.Distribution.Frequencies,
        `SliceOscillations.Distribution.Clusters,
        `SliceOscillations.Distribution.Endpoints,
        `SliceOscillations.Distribution.Peak,
        `SliceOscillations.Distribution.Moments,
        `SliceOscillations.Distribution.Shift,
        `SliceOscillations.Distribution.CompactTests,
        `SliceOscillations.Distribution.Windows,
        `SliceOscillations.Distribution.WindowLaw,
        `SliceOscillations.Distribution.Process,
        `SliceOscillations.Distribution.Correlation,
        `SliceOscillations.Distribution.Balance,
        `SliceOscillations.Distribution.Syndetic,
        `SliceOscillations.Distribution.Rigidity,
        `SliceOscillations.Distribution.LagRange,
        `SliceOscillations.Distribution.Pairs,
        `SliceOscillations.Distribution.LagLaw,
        `SliceOscillations.Distribution.Main,
        `SliceOscillations.Distribution].contains mod then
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
