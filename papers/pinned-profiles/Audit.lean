import PinnedProfiles
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/pinned-profiles/Audit.lean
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
    if (`PinnedProfiles).isPrefixOf mod then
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
  unless m == 37 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms PinnedProfiles.eventual_energy
#print axioms PinnedProfiles.sum_roots
#print axioms PinnedProfiles.observed
#print axioms PinnedProfiles.moving_energy
#print axioms PinnedProfiles.choose_gaps
#print axioms PinnedProfiles.choose_power
#print axioms PinnedProfiles.Block.margins
#print axioms PinnedProfiles.ranked_energy
#print axioms PinnedProfiles.witness_energy
#print axioms PinnedProfiles.inaccurate_mass
#print axioms PinnedProfiles.light_tail
#print axioms PinnedProfiles.all_tests
#print axioms PinnedProfiles.profiles
#print axioms PinnedProfiles.Window.macro_product
#print axioms PinnedProfiles.Window.angle_injective
#print axioms PinnedProfiles.select_offset
#print axioms PinnedProfiles.micro_bound
#print axioms PinnedProfiles.heavy_sibling
#print axioms PinnedProfiles.covariance
#print axioms PinnedProfiles.component_bound
