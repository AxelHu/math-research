import ClockSource
import ClockExample
import ObservedTests
import WorkedValues
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check the explicit tests and the three worked examples for paper 346. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut allCount := 0
  let mut allProofs := 0
  for mod in #[`ClockSource, `ClockExample, `ObservedTests, `WorkedValues] do
    let some index := env.getModuleIdx? mod | throwError "missing module {mod}"
    let data := env.header.moduleData[index.toNat]!
    let mut proofs := 0
    for name in data.constNames do
      let some ci := env.checked.get.find? name | throwError "missing declaration {name}"
      if ci.isUnsafe then throwError "unsafe declaration {name}"
      if ci.isPartial then
        let .str parent "_unsafe_rec" := name | throwError "partial declaration {name}"
        let some (.defnInfo body) := env.checked.get.find? parent |
          throwError "missing total parent of {name}"
        unless body.safety == .safe do throwError "non-total {parent}"
      else
        for dep in ci.getUsedConstantsAsSet do
          if let .str _ "_unsafe_rec" := dep then
            throwError "{name} uses compiler auxiliary {dep}"
      match ci with
      | .axiomInfo _ => throwError "extra axiom {name}"
      | .thmInfo _ => proofs := proofs + 1
      | _ => pure ()
      let (_, st) := ((CollectAxioms.collect name).run env).run audit
      audit := st
    unless proofs > 0 do throwError "no theorems in {mod}"
    modules := modules + 1
    allProofs := allProofs + proofs
    allCount := allCount + data.constNames.size
    logInfo m!"CHECKED {mod} {data.constNames.size} declarations / {proofs} proof constants"
  for a in audit.axioms do
    unless #[`propext, `Quot.sound, `Classical.choice].contains a do
      throwError "unexpected axiom {a}"
  logInfo m!"AXIOM_AUDIT_PASS {modules} modules / {allCount} declarations / {allProofs} proof constants {audit.axioms}"

/-- Trace the type and value dependencies of the public entry points. -/
private def checkRoute (env : Environment) (goal : Name) (other : Array Name) (required : Array Name) : Elab.Command.CommandElabM Unit := do
  let (_, st) := ((CollectAxioms.collect goal).run env).run {}
  for name in required do
    unless st.visited.contains name do throwError "{goal} misses {name}"
  for mod in other do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    for name in env.header.moduleData[idx.toNat]!.constNames do
      if st.visited.contains name then throwError "{goal} uses {name} from {mod}"
  logInfo m!"ROUTE_PASS {goal} uses {required.size} required steps and excludes {other}"

run_cmd do
  let env ← getEnv
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.counterexample
    #[`ObservedTests, `WorkedValues]
    #[`CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.source_ergodic,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.source_ac,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.phases,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.condition,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.unique_bits,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.bits,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.prices,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.small_window,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.thin_window,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.nominal,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.product,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.dimension,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.two_families,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.centres_grow,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.price,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.late_unique]
  checkRoute env `CutOverlaps.History.Junction.Witness.Translations.forced_iff
    #[`ClockSource, `ClockExample, `WorkedValues]
    #[`CutOverlaps.History.Junction.Witness.Translations.least_iff,
      `CutOverlaps.History.Junction.Witness.Translations.tangent,
      `CutOverlaps.History.Junction.Witness.Translations.criterion,
      `CutOverlaps.History.Junction.Witness.Translations.constant,
      `CutOverlaps.History.Junction.Witness.Translations.independent_of_point,
      `linearIndependent_iff_card_le_finrank_span]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Alternating.switch
    #[`ClockSource, `ClockExample, `ObservedTests]
    #[`CutOverlaps.History.Junction.Witness.Windows.Alternating.strict_third,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.exact_window,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.exact_row,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.dimension,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.bits]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Lengths.Rare.contrast
    #[`ClockSource, `ClockExample, `ObservedTests]
    #[`CutOverlaps.History.Junction.Witness.Windows.Lengths.criterion,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.sharp,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Rare.means,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Rare.positive]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Lengths.empty_centre
    #[`ClockSource, `ClockExample, `ObservedTests]
    #[`CutOverlaps.History.Junction.Witness.Windows.Alternating.phases,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.mass,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.bits_per_letter,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.offsets_valid]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Lengths.attained
    #[`ClockSource, `ClockExample, `ObservedTests]
    #[`CutOverlaps.History.Junction.Witness.Windows.Alternating.phases,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.marginal,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.bound,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Centre.error]

#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.mark_m
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.mark_m
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.step
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.step
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.shift_phase
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.shift_phase
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.stationary
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.stationary
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.source_ergodic
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.source_ergodic
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.splice_phase
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.splice_phase
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.phase_ac
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.phase_ac
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.source_ac
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.source_ac
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.phases
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.phases
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.ends
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.ends
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.row_measure
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.row_measure
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.row_mass
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.row_mass
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.condition
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.condition
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.mass
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.mass
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.marginal
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.marginal
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.active
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.active
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.unique_bits
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.unique_bits
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.bits
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.bits
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.row_cost
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.row_cost
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.bounds
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.bounds
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.scaling
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.scaling
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.rate
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.rate
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.dimension
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.dimension
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.proper
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.proper
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.prices
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.prices
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.two_families
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.two_families
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.small_window
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.small_window
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.thin_window
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.thin_window
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.centres_grow
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.centres_grow
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.nominal
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.nominal
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.product
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.product
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.counterexample
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Cyclic.counterexample
#check CutOverlaps.History.Junction.Witness.Translations.constant
#print axioms CutOverlaps.History.Junction.Witness.Translations.constant
#check CutOverlaps.History.Junction.Witness.Translations.independent_of_point
#print axioms CutOverlaps.History.Junction.Witness.Translations.independent_of_point
#check CutOverlaps.History.Junction.Witness.Translations.criterion
#print axioms CutOverlaps.History.Junction.Witness.Translations.criterion
#check CutOverlaps.History.Junction.Witness.Translations.tangent
#print axioms CutOverlaps.History.Junction.Witness.Translations.tangent
#check CutOverlaps.History.Junction.Witness.Translations.least_iff
#print axioms CutOverlaps.History.Junction.Witness.Translations.least_iff
#check CutOverlaps.History.Junction.Witness.Translations.forced_iff
#print axioms CutOverlaps.History.Junction.Witness.Translations.forced_iff
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.strict_third
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.strict_third
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.switch
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.switch
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Rare.masses
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Rare.masses
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Rare.positive
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Rare.positive
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Rare.means
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Rare.means
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Rare.contrast
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Rare.contrast
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.empty_centre
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.empty_centre
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.attained
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.attained
