import SliceOscillations.Spectrum
import Lean.Util.CollectAxioms

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut count := 0
  let mut proof := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`SliceOscillations.Spectrum.Residual,
        `SliceOscillations.Spectrum.Filters,
        `SliceOscillations.Spectrum.Coefficients,
        `SliceOscillations.Spectrum.Multiplier,
        `SliceOscillations.Spectrum.Parseval,
        `SliceOscillations.Spectrum.Band,
        `SliceOscillations.Spectrum.Cut,
        `SliceOscillations.Spectrum.Localization,
        `SliceOscillations.Spectrum.Arithmetic,
        `SliceOscillations.Spectrum.Strict,
        `SliceOscillations.Spectrum.Centered,
        `SliceOscillations.Spectrum.Atoms,
        `SliceOscillations.Spectrum.PerfectSupport,
        `SliceOscillations.Spectrum.SpectralIdentity,
        `SliceOscillations.Spectrum.Polynomials,
        `SliceOscillations.Spectrum.Geometric,
        `SliceOscillations.Spectrum.Modulated,
        `SliceOscillations.Spectrum.FourierBohr,
        `SliceOscillations.Spectrum.QuarterTurn,
        `SliceOscillations.Spectrum.Radians,
        `SliceOscillations.Spectrum.Loss,
        `SliceOscillations.Spectrum.Quadratic,
        `SliceOscillations.Spectrum.Dyadic,
        `SliceOscillations.Spectrum.ShellEnergy,
        `SliceOscillations.Spectrum.Annuli,
        `SliceOscillations.Spectrum.PowerEnvelope,
        `SliceOscillations.Spectrum.Radial,
        `SliceOscillations.Spectrum.LagWindows,
        `SliceOscillations.Spectrum.LogEnvelope,
        `SliceOscillations.Spectrum.Dini,
        `SliceOscillations.Spectrum].contains mod then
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
  unless m == 31 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {count} declarations / {proof} proof constants; {audit.axioms}"
