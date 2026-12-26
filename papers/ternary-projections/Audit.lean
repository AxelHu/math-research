import TernaryProjections
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Check all eight modules, including the three foundational chapters. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut allCount := 0
  let mut allProofs := 0
  for mod in #[`TernaryProjections.Quotients, `TernaryProjections.Competition,
      `TernaryProjections.Delayed, `TernaryProjections.Isolation, `TernaryProjections.Carries,
      `TernaryProjections.Example, `TernaryProjections.Recovery, `TernaryProjections] do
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

open CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation

#check small_table
#print axioms small_table
#check residue_gain
#print axioms residue_gain
#check block_lower
#print axioms block_lower
#check unmatched_lower
#print axioms unmatched_lower
#check exact_cost
#print axioms exact_cost
#check power_exact
#print axioms power_exact
#check coordinate_exact
#print axioms coordinate_exact
#check exact_projection
#print axioms exact_projection
#check height_test
#print axioms height_test
#check finite_decision
#print axioms finite_decision
#check isolated_minimum
#print axioms isolated_minimum
#check residue_superadd
#print axioms residue_superadd
#check cost_upper
#print axioms cost_upper
#check bracket
#print axioms bracket
#check integer_value
#print axioms integer_value
#check keep_deviation
#print axioms keep_deviation
#check drop
#print axioms drop
#check upper_gap
#print axioms upper_gap
#check strict_test
#print axioms strict_test
#check recovery
#print axioms recovery
#check rises
#print axioms rises
#check falls
#print axioms falls
#check step_bracket
#print axioms step_bracket
#check summable_width
#print axioms summable_width
#check entropy_log
#print axioms entropy_log
#check no_tie
#print axioms no_tie
#check trial_counts
#print axioms trial_counts
#check irreversible
#print axioms irreversible
#check counts_select
#print axioms counts_select
#check exact_switch
#print axioms exact_switch
#check blend_close
#print axioms blend_close
#check stacked_mix
#print axioms stacked_mix
#check endpoints
#print axioms endpoints
#check undo_spread
#print axioms undo_spread
#check support_stack
#print axioms support_stack
#check amplified_deviation
#print axioms amplified_deviation
#check power_drop
#print axioms power_drop
#check choose_length
#print axioms choose_length
#check time_bound
#print axioms time_bound
#check height_gap
#print axioms height_gap
#check polynomial_recovery
#print axioms polynomial_recovery
#check Spectrum.fresh_digit
#print axioms Spectrum.fresh_digit
#check Spectrum.digit_loss
#print axioms Spectrum.digit_loss
#check Spectrum.doubled
#print axioms Spectrum.doubled
#check Spectrum.coin_bound
#print axioms Spectrum.coin_bound
#check Spectrum.batch_bound
#print axioms Spectrum.batch_bound
#check Spectrum.pick_frequency
#print axioms Spectrum.pick_frequency
#check Spectrum.uniform_loss
#print axioms Spectrum.uniform_loss
#check Spectrum.ninth_gap
#print axioms Spectrum.ninth_gap
#check Spectrum.ninth_recovery
#print axioms Spectrum.ninth_recovery
#check FourDigits.count_step
#print axioms FourDigits.count_step
#check FourDigits.adjacencies
#print axioms FourDigits.adjacencies
#check FourDigits.tally_eq
#print axioms FourDigits.tally_eq
#check FourDigits.tree_contract
#print axioms FourDigits.tree_contract
#check FourDigits.geometric_width
#print axioms FourDigits.geometric_width
#check FourDigits.rounded_bound
#print axioms FourDigits.rounded_bound
#check FourDigits.log_bounds
#print axioms FourDigits.log_bounds
#check FourDigits.checked
#print axioms FourDigits.checked
#check FourDigits.both_entropies
#print axioms FourDigits.both_entropies
#check FourDigits.first_collision
#print axioms FourDigits.first_collision
#check FourDigits.first_deficit
#print axioms FourDigits.first_deficit
#check FourDigits.dimension_interval
#print axioms FourDigits.dimension_interval
#check FourDigits.first_winner
#print axioms FourDigits.first_winner
#check Scalar.fair_word
#print axioms Scalar.fair_word
#check Scalar.series_sum
#print axioms Scalar.series_sum
#check Scalar.projected_series
#print axioms Scalar.projected_series
#check Scalar.dimension_eq
#print axioms Scalar.dimension_eq
#check Scalar.rational
#print axioms Scalar.rational
#check Scalar.powers
#print axioms Scalar.powers
#check Scalar.classification
#print axioms Scalar.classification
#check Scalar.integer_dimension
#print axioms Scalar.integer_dimension
#check Scalar.worked_example
#print axioms Scalar.worked_example

#check ThirdValue.certified
#print axioms ThirdValue.certified
#check ThirdValue.checks
#print axioms ThirdValue.checks
#check ThirdValue.shifts
#print axioms ThirdValue.shifts
#check ThirdValue.window_bound
#print axioms ThirdValue.window_bound
#check ThirdValue.adjacent
#print axioms ThirdValue.adjacent
#check ThirdValue.apart
#print axioms ThirdValue.apart
#check ThirdValue.stacked
#print axioms ThirdValue.stacked
#check ThirdValue.oriented
#print axioms ThirdValue.oriented
#check ThirdValue.unit_bound
#print axioms ThirdValue.unit_bound
#check ThirdValue.separated
#print axioms ThirdValue.separated
#check ThirdValue.order_of_values
#print axioms ThirdValue.order_of_values
#check ThirdValue.third_value
#print axioms ThirdValue.third_value
#check ThirdValue.doubled_iff
#print axioms ThirdValue.doubled_iff
#check ThirdValue.scalar_third
#print axioms ThirdValue.scalar_third
