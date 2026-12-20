import AnalyticOverlaps
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/analytic-overlaps/Audit.lean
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
    if (`AnalyticOverlaps).isPrefixOf mod then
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
  unless m == 165 do throwError "unexpected count: {m}"

  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms AnalyticOverlaps.Sheets.eventual_high_genus
#print axioms AnalyticOverlaps.Test.information_of_annular
#print axioms AnalyticOverlaps.Field.generated_dichotomy
#print axioms AnalyticOverlaps.Field.word_translations
#print axioms AnalyticOverlaps.Guard.core_of_small_step
#print axioms AnalyticOverlaps.Guard.history_event
#print axioms AnalyticOverlaps.Slot.product_entropy
#print axioms AnalyticOverlaps.Field.generate_constant
#print axioms AnalyticOverlaps.Guard.guard_return_sum
#print axioms AnalyticOverlaps.Slot.entropy_of_guard_graphs
#print axioms AnalyticOverlaps.Field.generate_family
#print axioms AnalyticOverlaps.Field.ratios_or_projective
#print axioms AnalyticOverlaps.Field.compact_lower
#print axioms AnalyticOverlaps.Field.FastOn.executions
#print axioms AnalyticOverlaps.Field.FastOn.embeddings
#print axioms AnalyticOverlaps.Limit.product_series
#print axioms AnalyticOverlaps.Limit.all_refinements
#print axioms AnalyticOverlaps.Limit.rate_at_parameters
#print axioms AnalyticOverlaps.Limit.entropy_rate
#print axioms AnalyticOverlaps.Limit.rate_by_contradiction
#print axioms AnalyticOverlaps.Field.Attractor.coordinate
#print axioms AnalyticOverlaps.Field.IntervalBranch.injective
#print axioms AnalyticOverlaps.Field.common_tubes
#print axioms AnalyticOverlaps.Field.interval_alternative
#print axioms AnalyticOverlaps.Field.no_lower_alternative
#print axioms AnalyticOverlaps.Field.IntervalModel.guarded
