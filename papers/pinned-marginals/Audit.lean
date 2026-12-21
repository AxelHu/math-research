import PairedEntropy
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/pinned-marginals/Audit.lean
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
    if (`PairedEntropy).isPrefixOf mod then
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
  unless m == 45 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms PairedEntropy.eventual_euclidean
#print axioms PairedEntropy.eventual_product
#print axioms PairedEntropy.eventual_paired
#print axioms PairedEntropy.finite_energy
#print axioms PairedEntropy.exp_energy
#print axioms PairedEntropy.polar_from_geometry
#print axioms PairedEntropy.euclidean_grid
#print axioms PairedEntropy.gram
#print axioms PairedEntropy.grid_count
#print axioms PairedEntropy.pair_upper
#print axioms PairedEntropy.polar_sum
#print axioms PairedEntropy.selected_iff
#print axioms PairedEntropy.conditional_cross
#print axioms PairedEntropy.light_spatial
#print axioms PairedEntropy.pair_posterior
#print axioms PairedEntropy.angular_terminal
#print axioms PairedEntropy.reverse_cap
#print axioms PairedEntropy.clock_bits
#print axioms PairedEntropy.reverse_location
#print axioms PairedEntropy.observed_tail
#print axioms PairedEntropy.angular_tail
#print axioms PairedEntropy.eventual_budget
