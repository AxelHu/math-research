import DependentOverlaps
import Lean.Util.CollectAxioms

/-! Collect the axioms of every declaration in all proof modules and the root import. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut declarations := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`DependentOverlaps).isPrefixOf mod then
      let mut count := 0
      let mut thms := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => thms := thms + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        count := count + 1
      logInfo m!"{mod} has {count} constants and {thms} proof constants"
      modules := modules + 1
      declarations := declarations + count
      proofs := proofs + thms
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless modules == 19 do throwError "unexpected count {modules}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {declarations} declarations / {proofs} proof constants"
  logInfo m!"Dependencies {audit.axioms}"

#print axioms DependentOverlaps.Reveal.CutBounds.dyadic
#print axioms DependentOverlaps.Reveal.CutBounds.initial
#print axioms DependentOverlaps.Reveal.AveragedBounds.normalize
#print axioms DependentOverlaps.Reveal.AveragedBounds.exponential
#print axioms DependentOverlaps.Reveal.erase_double_sum
#print axioms DependentOverlaps.Reveal.SectionBounds.average
#print axioms DependentOverlaps.Reveal.SectionBounds.exponential
#print axioms DependentOverlaps.Reveal.fiber_swap
#print axioms DependentOverlaps.Reveal.thin_product
#print axioms DependentOverlaps.Reveal.mass_mono_condition
#print axioms DependentOverlaps.Reveal.Comparison.entropy_le
#print axioms DependentOverlaps.Reveal.Comparison.kl_antitone
#print axioms DependentOverlaps.Reveal.Minorizes.partial
#print axioms DependentOverlaps.Reveal.Comparison.product_section
#print axioms DependentOverlaps.Reveal.Comparison.local_step
#print axioms DependentOverlaps.Reveal.Comparison.sections
#print axioms DependentOverlaps.Reveal.random_reveal
#print axioms DependentOverlaps.Reveal.random_reveal_table
#print axioms DependentOverlaps.Reveal.random_reveal_bits
#print axioms DependentOverlaps.Reveal.PairBound.exponential
#print axioms DependentOverlaps.Reveal.Quasi.random_reveal_words
#print axioms DependentOverlaps.Reveal.CutBounds.potential_step
#print axioms DependentOverlaps.Reveal.CutBounds.direct
#print axioms DependentOverlaps.Reveal.SectionBounds.direct
#print axioms DependentOverlaps.Reveal.random_reveal_direct
#print axioms DependentOverlaps.Reveal.Quasi.words_direct
