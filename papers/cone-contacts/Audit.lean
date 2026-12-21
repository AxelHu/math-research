import ContactProfiles
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/cone-contacts/Audit.lean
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
    if (`ContactProfiles).isPrefixOf mod then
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
  unless m == 14 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms ContactProfiles.Section.attained
#print axioms ContactProfiles.Section.omega_attained
#print axioms ContactProfiles.Section.omega_right
#print axioms ContactProfiles.Section.omega_littleO
#print axioms ContactProfiles.Section.Anchor.H_attained
#print axioms ContactProfiles.Section.Anchor.from_contact
#print axioms ContactProfiles.Section.Anchor.to_contact
#print axioms ContactProfiles.tangent_scaled
#print axioms ContactProfiles.Section.Anchor.upper
#print axioms ContactProfiles.Section.Anchor.winners_below
#print axioms ContactProfiles.Section.Anchor.lower
#print axioms ContactProfiles.Section.Anchor.sharp_comparison
#print axioms ContactProfiles.AffineData.H_eq
#print axioms ContactProfiles.AffineData.omega_eq
#print axioms ContactProfiles.AffineData.sharp
#print axioms ContactProfiles.QuotientData.Ambient.subset_actual
#print axioms ContactProfiles.QuotientData.zero_iff
#print axioms ContactProfiles.QuotientData.newHeights_eq
#print axioms ContactProfiles.QuotientData.domination_iff
#print axioms ContactProfiles.QuotientData.stability_iff
#print axioms ContactProfiles.QuotientData.Ambient.reduction
#print axioms ContactProfiles.QuotientData.actual_littleO
