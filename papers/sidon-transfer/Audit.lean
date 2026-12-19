import SidonTransfer
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/sidon-transfer/Audit.lean
Only SidonTransfer and its submodules are local in this closure.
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
  let mut own := 0
  let mut ownTs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SidonTransfer).isPrefixOf mod then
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
      if (`SidonTransfer).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 15 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms SidonTransfer.align
#print axioms SidonTransfer.translated
#print axioms SidonTransfer.translate_many
#print axioms SidonTransfer.rounded

#print axioms SidonTransfer.Affine.occupancy
#print axioms SidonTransfer.Affine.simultaneous
#print axioms SidonTransfer.Affine.large_scales
#print axioms SidonTransfer.translated_affine

#print axioms SidonTransfer.Separated.prefix_coverage
#print axioms SidonTransfer.Separated.target_gap

#print axioms SidonTransfer.allocate
#print axioms SidonTransfer.quota_sidon
#print axioms SidonTransfer.floor_increment
#print axioms SidonTransfer.shell_budget

#print axioms SidonTransfer.Affine.weighted_shells
#print axioms SidonTransfer.Transfer.selected_pieces
#print axioms SidonTransfer.Transfer.image_set

#print axioms SidonTransfer.Transfer.main_profile

#print axioms SidonTransfer.Exponents.choose_counts
#print axioms SidonTransfer.Exponents.attained_eq
#print axioms SidonTransfer.Exponents.prime_nearFull
#print axioms SidonTransfer.Exponents.prime_attained_eq
#print axioms SidonTransfer.Exponents.prime_half_attainment
#print axioms SidonTransfer.Exponents.half_upper

#print axioms SidonTransfer.Exponents.peak_transfer

#print axioms SidonTransfer.MetricDilation.prime_subset_sidon
#print axioms SidonTransfer.MetricDilation.cutoff_extra_subsingleton
#print axioms SidonTransfer.MetricDilation.ae_tendsto_of_summable_squares
#print axioms SidonTransfer.MetricDilation.rounded_prime_metric_from_grids
