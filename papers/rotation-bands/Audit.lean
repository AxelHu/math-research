import PinnedBands
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/rotation-bands/Audit.lean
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
    if (`PinnedBands).isPrefixOf mod then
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
  unless m == 7 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms PinnedBands.pin_differential
#print axioms PinnedBands.common_kernel
#print axioms PinnedBands.common_row
#print axioms PinnedBands.tangent_independent
#print axioms PinnedBands.energy_drop
#print axioms PinnedBands.lazy_displacement
#print axioms PinnedBands.word_cost
#print axioms PinnedBands.lazy_iteration
#print axioms PinnedBands.joint_rank
#print axioms PinnedBands.calendar_price
#print axioms PinnedBands.dropped_weight
#print axioms PinnedBands.coarse_cap
#print axioms PinnedBands.joint_cap
#print axioms PinnedBands.divide_calendar
#print axioms PinnedBands.unique_predecessor
#print axioms PinnedBands.path_mem
#print axioms PinnedBands.count_initial
#print axioms PinnedBands.high_integral
#print axioms PinnedBands.one_stop
#print axioms PinnedBands.along_prefixes
#print axioms PinnedBands.conditional_ball
