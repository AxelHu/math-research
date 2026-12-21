import CircleLists
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/circle-lists/Audit.lean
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
    if (`CircleLists).isPrefixOf mod then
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
  unless m == 140 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms CircleLists.short_list
#print axioms CircleLists.spectral_excess
#print axioms CircleLists.spectral_list
#print axioms CircleLists.Integral.spectral_excess
#print axioms CircleLists.Integral.list_excess
#print axioms CircleLists.Integral.spectral_list
#print axioms CircleLists.Integral.mass_list
#print axioms CircleLists.Integral.spectral_windows
#print axioms CircleLists.Integral.gaussian_comparison
#print axioms CircleLists.Integral.erase_masks
#print axioms CircleLists.Integral.moment_windows
#print axioms CircleLists.Integral.Witnesses.fee
#print axioms CircleLists.Integral.eighth_windows
#print axioms CircleLists.Ordered.Weights.ordered_tt
#print axioms CircleLists.Ordered.Average.pin_comparison
#print axioms CircleLists.Ordered.Average.spatial_small
#print axioms CircleLists.Ordered.Average.spatial_scales
#print axioms CircleLists.Ordered.Hilbert.exact_scales
#print axioms CircleLists.Ordered.Hilbert.radial_hs
#print axioms CircleLists.Ordered.Radial.spectral_hs
#print axioms CircleLists.Ordered.Radial.row_hs_derivative
#print axioms CircleLists.Ordered.Radial.spectral_scales
#print axioms CircleLists.Parameters.constants
#print axioms CircleLists.Parameters.line_saving
#print axioms CircleLists.Parameters.active
#print axioms CircleLists.Parameters.recovery
