import PinnedFourier
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/pinned-fourier/Audit.lean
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
    if (`PinnedFourier).isPrefixOf mod then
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
  unless m == 22 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, {audit.axioms}"

#print axioms PinnedFourier.Records.Tree.fourScore_sum
#print axioms PinnedFourier.Records.Tree.survivors_count
#print axioms PinnedFourier.Records.Tree.record_spec
#print axioms PinnedFourier.Records.Tree.inverse_sum
#print axioms PinnedFourier.Records.Tree.tube
#print axioms PinnedFourier.Records.Tree.tagged_tube
#print axioms PinnedFourier.Records.inverse_coordinate
#print axioms PinnedFourier.Records.Grid.inverse_bound
#print axioms PinnedFourier.Records.normalNet_volume
#print axioms PinnedFourier.Records.Grid.prune
#print axioms PinnedFourier.Records.normal_exists
#print axioms PinnedFourier.Records.sphere_cover
#print axioms PinnedFourier.Records.SphereCover.record_count
#print axioms PinnedFourier.Records.Tree.heavy_normal
#print axioms PinnedFourier.Records.rounded_eligible
#print axioms PinnedFourier.Records.Grid.narrow
#print axioms PinnedFourier.Records.Step.next_four
#print axioms PinnedFourier.Records.Chain.iterate_bound
#print axioms PinnedFourier.Records.Chain.terminal_four
#print axioms PinnedFourier.Records.Chain.fold_cost_four
#print axioms PinnedFourier.Records.Chain.fold_cost
#print axioms PinnedFourier.Records.segment_value
#print axioms PinnedFourier.Records.Segment.projected
#print axioms PinnedFourier.Records.Segment.centres
#print axioms PinnedFourier.Records.Grid.spread_of_segments
#print axioms PinnedFourier.Records.Grid.tube_of_segments
#print axioms PinnedFourier.Records.Step.Chart.located
#print axioms PinnedFourier.Records.Step.Chart.discard
#print axioms PinnedFourier.Records.Step.Chart.next_four
#print axioms PinnedFourier.Records.Chain.geometric_cost
