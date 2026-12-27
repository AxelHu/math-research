import OneStatePair
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Audit the declarations and trace both routes to the original hypotheses. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut modules := 0
  let mut allCount := 0
  let mut allProofs := 0
  for mod in #[
      `OneStatePair.PairEstimates, `OneStatePair.PairWindows, `OneStatePair.PairSearch,
      `OneStatePair.PairFrequency, `OneStatePair.PairPeriod, `OneStatePair.PairLaw,
      `OneStatePair.PairRecovery, `OneStatePair.PairLine,
      `OneStatePair.Alternating, `OneStatePair.PairRational, `OneStatePair.Example,
      `OneStatePair.WeightedRows, `OneStatePair.WeightedMenu, `OneStatePair.MeanLength,
      `OneStatePair.LengthCriterion, `OneStatePair.WindowRatio,
      `OneStatePair] do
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
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Rows.dimension
    #[`OneStatePair.PairRecovery]
    #[`CutOverlaps.History.Junction.Witness.Windows.Rows.original,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.cyclic,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.product_mean,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.factor_mean,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.transfer_mean,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.price_eq,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.search,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.limit_minimum,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.robust,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.identified,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.uniform,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.consistent,
      `CutOverlaps.History.Junction.Witness.Windows.Schedule.first_limit,
      `CutOverlaps.History.Junction.Witness.Windows.Schedule.runner_limit,
      `CutOverlaps.History.Junction.Witness.Windows.Schedule.gap_criterion,
      `CutOverlaps.History.Junction.Witness.Windows.row_loss_exact,
      `CutOverlaps.History.Junction.Witness.Windows.sample_bounds,
      `CutOverlaps.History.Junction.Witness.Windows.menu_compress]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.original
    #[`OneStatePair.PairFrequency, `OneStatePair.PairPeriod, `OneStatePair.PairLaw]
    #[`CutOverlaps.History.Junction.Witness.Windows.robust_window,
      `CutOverlaps.History.Junction.Witness.Windows.force_finite,
      `CutOverlaps.History.Junction.Witness.Windows.menu_compress,
      `CutOverlaps.History.Junction.Witness.Windows.Schedule.first_limit,
      `CutOverlaps.History.Junction.Witness.Windows.triangular,
      `CutOverlaps.History.Junction.Witness.Windows.coverage,
      `CutOverlaps.History.Junction.Witness.Windows.sample_bounds]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.relative
    #[`OneStatePair.PairFrequency, `OneStatePair.PairPeriod, `OneStatePair.PairLaw]
    #[`CutOverlaps.History.Junction.Witness.Windows.fixed_identification,
      `CutOverlaps.History.Junction.Witness.Windows.Schedule.lock,
      `CutOverlaps.History.Junction.Witness.Windows.Schedule.runner_limit,
      `CutOverlaps.History.Junction.Witness.Windows.Schedule.gap_criterion]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Alternating.dimension
    #[`OneStatePair.PairRecovery]
    #[`CutOverlaps.History.Junction.Witness.Windows.Alternating.law,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.source_ergodic,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.source_ac,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.phases,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.condition,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.word_bits,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.bits,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.rate,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.conditional_rate,
      `CutOverlaps.History.Junction.Witness.Windows.short_value]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Alternating.reversal
    #[`OneStatePair.PairRecovery]
    #[`CutOverlaps.History.Junction.Witness.Windows.Alternating.dimension,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.total_reading,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.late_ratio,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.exact_row,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.high_window,
      `CutOverlaps.History.Junction.Witness.Windows.short_second,
      `CutOverlaps.History.Junction.Witness.Windows.row_entire,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.late_unique,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.unique_minimum]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Alternating.classification
    #[`OneStatePair.Example, `OneStatePair.PairRecovery]
    #[`CutOverlaps.History.Junction.Witness.Windows.Alternating.live_word,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.digits_unique,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.cross]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Lengths.original
    #[`OneStatePair.PairRecovery, `OneStatePair.LengthCriterion, `OneStatePair.WindowRatio]
    #[`CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.relative,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.minimum,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.runner,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.gap,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.identified,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.robust,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.select_row,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.first_attained,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.second_attained,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.compare,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.compress,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.uniform,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.entropy,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.robust]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Lengths.criterion
    #[`OneStatePair.PairRecovery, `OneStatePair.WindowRatio]
    #[`CutOverlaps.History.Junction.Witness.Windows.Lengths.dimension,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.sharp,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.first_exact,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.true_value,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.exact_rate,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.row_eq,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.mixture,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.short,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.minimum,
      `CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed.Isolation.powers_cost]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Lengths.wide
    #[`OneStatePair.PairRecovery, `OneStatePair.LengthCriterion]
    #[`CutOverlaps.History.Junction.Witness.Windows.Lengths.visits_pos,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.visits_div_letters,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.offsets_long,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.wide_long,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.relative,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.cyclic,
      `CutOverlaps.History.Junction.Witness.Windows.Rows.positive_rows]
  checkRoute env `CutOverlaps.History.Junction.Witness.Windows.Lengths.calibrated
    #[`OneStatePair.PairRecovery, `OneStatePair.LengthCriterion]
    #[`CutOverlaps.History.Junction.Witness.Windows.Lengths.bits_per_letter,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.exact_scores,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.short,
      `CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.short_second,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.bits,
      `CutOverlaps.History.Junction.Witness.Windows.Alternating.distinct]

#print CutOverlaps.History.Junction.Witness.Windows.menu
#print CutOverlaps.History.Junction.Witness.Windows.doubleMenu
#print CutOverlaps.History.Junction.Witness.Windows.priced
#print CutOverlaps.History.Junction.Witness.Windows.Schedule.Consistent
#print CutOverlaps.History.Junction.Witness.Windows.survives
#print CutOverlaps.History.Junction.Witness.Windows.witnessed
#print CutOverlaps.History.Junction.Witness.Windows.removed
#print CutOverlaps.History.Junction.Witness.Windows.Rows.ResidueLaw
#print CutOverlaps.History.Junction.Witness.Windows.Rows.reachable
#print CutOverlaps.History.Junction.Witness.Windows.Rows.single
#print CutOverlaps.History.Junction.Witness.Windows.Rows.Recovery
#print CutOverlaps.History.Junction.Witness.Windows.Rows.rowScore
#print CutOverlaps.History.Junction.Witness.Windows.Rows.minimum

#check CutOverlaps.History.Junction.Witness.Windows.weighted_error
#print axioms CutOverlaps.History.Junction.Witness.Windows.weighted_error
#check CutOverlaps.History.Junction.Witness.Windows.signed_info
#print axioms CutOverlaps.History.Junction.Witness.Windows.signed_info
#check CutOverlaps.History.Junction.Witness.Windows.mean_compare
#print axioms CutOverlaps.History.Junction.Witness.Windows.mean_compare
#check CutOverlaps.History.Junction.Witness.Windows.weighted_pull
#print axioms CutOverlaps.History.Junction.Witness.Windows.weighted_pull
#check CutOverlaps.History.Junction.Witness.Windows.middle_eq
#print axioms CutOverlaps.History.Junction.Witness.Windows.middle_eq
#check CutOverlaps.History.Junction.Witness.Windows.sandwich
#print axioms CutOverlaps.History.Junction.Witness.Windows.sandwich
#check CutOverlaps.History.Junction.Witness.Windows.coverage
#print axioms CutOverlaps.History.Junction.Witness.Windows.coverage
#check CutOverlaps.History.Junction.Witness.Windows.sample_sandwich
#print axioms CutOverlaps.History.Junction.Witness.Windows.sample_sandwich
#check CutOverlaps.History.Junction.Witness.Windows.sample_bounds
#print axioms CutOverlaps.History.Junction.Witness.Windows.sample_bounds
#check CutOverlaps.History.Junction.Witness.Windows.window_bounds
#print axioms CutOverlaps.History.Junction.Witness.Windows.window_bounds
#check CutOverlaps.History.Junction.Witness.Windows.cheap_window
#print axioms CutOverlaps.History.Junction.Witness.Windows.cheap_window
#check CutOverlaps.History.Junction.Witness.Windows.uniform_rates
#print axioms CutOverlaps.History.Junction.Witness.Windows.uniform_rates
#check CutOverlaps.History.Junction.Witness.Windows.row_loss_exact
#print axioms CutOverlaps.History.Junction.Witness.Windows.row_loss_exact
#check CutOverlaps.History.Junction.Witness.Windows.row_transfer
#print axioms CutOverlaps.History.Junction.Witness.Windows.row_transfer
#check CutOverlaps.History.Junction.Witness.Windows.row_le
#print axioms CutOverlaps.History.Junction.Witness.Windows.row_le
#check CutOverlaps.History.Junction.Witness.Windows.mean_le
#print axioms CutOverlaps.History.Junction.Witness.Windows.mean_le
#check CutOverlaps.History.Junction.Witness.Windows.menu_finite
#print axioms CutOverlaps.History.Junction.Witness.Windows.menu_finite
#check CutOverlaps.History.Junction.Witness.Windows.menu_selected
#print axioms CutOverlaps.History.Junction.Witness.Windows.menu_selected
#check CutOverlaps.History.Junction.Witness.Windows.menu_compress
#print axioms CutOverlaps.History.Junction.Witness.Windows.menu_compress
#check CutOverlaps.History.Junction.Witness.Windows.doubleMenu_finite
#print axioms CutOverlaps.History.Junction.Witness.Windows.doubleMenu_finite
#check CutOverlaps.History.Junction.Witness.Windows.doubleMenu_bound
#print axioms CutOverlaps.History.Junction.Witness.Windows.doubleMenu_bound
#check CutOverlaps.History.Junction.Witness.Windows.scan_priced
#print axioms CutOverlaps.History.Junction.Witness.Windows.scan_priced
#check CutOverlaps.History.Junction.Witness.Windows.on_priced_menu
#print axioms CutOverlaps.History.Junction.Witness.Windows.on_priced_menu
#check CutOverlaps.History.Junction.Witness.Windows.scan_priced_second
#print axioms CutOverlaps.History.Junction.Witness.Windows.scan_priced_second
#check CutOverlaps.History.Junction.Witness.Windows.scan_window
#print axioms CutOverlaps.History.Junction.Witness.Windows.scan_window
#check CutOverlaps.History.Junction.Witness.Windows.scan_second
#print axioms CutOverlaps.History.Junction.Witness.Windows.scan_second
#check CutOverlaps.History.Junction.Witness.Windows.Schedule.scan
#print axioms CutOverlaps.History.Junction.Witness.Windows.Schedule.scan
#check CutOverlaps.History.Junction.Witness.Windows.Schedule.first_limit
#print axioms CutOverlaps.History.Junction.Witness.Windows.Schedule.first_limit
#check CutOverlaps.History.Junction.Witness.Windows.Schedule.runner_limit
#print axioms CutOverlaps.History.Junction.Witness.Windows.Schedule.runner_limit
#check CutOverlaps.History.Junction.Witness.Windows.Schedule.trapping
#print axioms CutOverlaps.History.Junction.Witness.Windows.Schedule.trapping
#check CutOverlaps.History.Junction.Witness.Windows.Schedule.lock
#print axioms CutOverlaps.History.Junction.Witness.Windows.Schedule.lock
#check CutOverlaps.History.Junction.Witness.Windows.Schedule.gap_criterion
#print axioms CutOverlaps.History.Junction.Witness.Windows.Schedule.gap_criterion
#check CutOverlaps.History.Junction.Witness.Windows.along
#print axioms CutOverlaps.History.Junction.Witness.Windows.along
#check CutOverlaps.History.Junction.Witness.Windows.fixed_width
#print axioms CutOverlaps.History.Junction.Witness.Windows.fixed_width
#check CutOverlaps.History.Junction.Witness.Windows.uniform_score
#print axioms CutOverlaps.History.Junction.Witness.Windows.uniform_score
#check CutOverlaps.History.Junction.Witness.Windows.window_limit
#print axioms CutOverlaps.History.Junction.Witness.Windows.window_limit
#check CutOverlaps.History.Junction.Witness.Windows.triangular
#print axioms CutOverlaps.History.Junction.Witness.Windows.triangular
#check CutOverlaps.History.Junction.Witness.Windows.first_limit
#print axioms CutOverlaps.History.Junction.Witness.Windows.first_limit
#check CutOverlaps.History.Junction.Witness.Windows.fixed_identification
#print axioms CutOverlaps.History.Junction.Witness.Windows.fixed_identification
#check CutOverlaps.History.Junction.Witness.Windows.relative
#print axioms CutOverlaps.History.Junction.Witness.Windows.relative
#check CutOverlaps.History.Junction.Witness.Windows.mean_loss
#print axioms CutOverlaps.History.Junction.Witness.Windows.mean_loss
#check CutOverlaps.History.Junction.Witness.Windows.force_finite
#print axioms CutOverlaps.History.Junction.Witness.Windows.force_finite
#check CutOverlaps.History.Junction.Witness.Windows.robust_window
#print axioms CutOverlaps.History.Junction.Witness.Windows.robust_window
#check CutOverlaps.History.Junction.Witness.Windows.original
#print axioms CutOverlaps.History.Junction.Witness.Windows.original
#check CutOverlaps.History.Junction.Witness.Windows.Rows.product_mean
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.product_mean
#check CutOverlaps.History.Junction.Witness.Windows.Rows.factor_mean
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.factor_mean
#check CutOverlaps.History.Junction.Witness.Windows.Rows.transfer_mean
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.transfer_mean
#check CutOverlaps.History.Junction.Witness.Windows.Rows.freq_price
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.freq_price
#check CutOverlaps.History.Junction.Witness.Windows.Rows.freq_eq
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.freq_eq
#check CutOverlaps.History.Junction.Witness.Windows.Rows.invariant_on_paths
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.invariant_on_paths
#check CutOverlaps.History.Junction.Witness.Windows.Rows.hit_value
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.hit_value
#check CutOverlaps.History.Junction.Witness.Windows.Rows.return_period
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.return_period
#check CutOverlaps.History.Junction.Witness.Windows.Rows.mass_cesaro
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.mass_cesaro
#check CutOverlaps.History.Junction.Witness.Windows.Rows.cycle_mean
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.cycle_mean
#check CutOverlaps.History.Junction.Witness.Windows.Rows.large_event
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.large_event
#check CutOverlaps.History.Junction.Witness.Windows.Rows.common_period
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.common_period
#check CutOverlaps.History.Junction.Witness.Windows.Rows.profile
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.profile
#check CutOverlaps.History.Junction.Witness.Windows.Rows.Profile.converges
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.Profile.converges
#check CutOverlaps.History.Junction.Witness.Windows.Rows.aligned
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.aligned
#check CutOverlaps.History.Junction.Witness.Windows.Rows.cyclic
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.cyclic
#check CutOverlaps.History.Junction.Witness.Windows.Rows.positive_rows
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.positive_rows
#check CutOverlaps.History.Junction.Witness.Windows.Rows.often
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.often
#check CutOverlaps.History.Junction.Witness.Windows.Rows.read_eq
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.read_eq
#check CutOverlaps.History.Junction.Witness.Windows.Rows.diag
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.diag
#check CutOverlaps.History.Junction.Witness.Windows.Rows.single_bounds
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.single_bounds
#check CutOverlaps.History.Junction.Witness.Windows.Rows.uniform
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.uniform
#check CutOverlaps.History.Junction.Witness.Windows.Rows.entropy
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.entropy
#check CutOverlaps.History.Junction.Witness.Windows.Rows.conditional_rate
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.conditional_rate
#check CutOverlaps.History.Junction.Witness.Windows.Rows.consistent
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.consistent
#check CutOverlaps.History.Junction.Witness.Windows.Rows.loss
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.loss
#check CutOverlaps.History.Junction.Witness.Windows.Rows.force_now
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.force_now
#check CutOverlaps.History.Junction.Witness.Windows.Rows.robust
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.robust
#check CutOverlaps.History.Junction.Witness.Windows.Rows.identified
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.identified
#check CutOverlaps.History.Junction.Witness.Windows.Rows.along_class
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.along_class
#check CutOverlaps.History.Junction.Witness.Windows.Rows.relative
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.relative
#check CutOverlaps.History.Junction.Witness.Windows.Rows.original
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.original
#check CutOverlaps.History.Junction.Witness.Windows.Rows.price_eq
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.price_eq
#check CutOverlaps.History.Junction.Witness.Windows.Rows.search
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.search
#check CutOverlaps.History.Junction.Witness.Windows.Rows.row_gap
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.row_gap
#check CutOverlaps.History.Junction.Witness.Windows.Rows.limit_minimum
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.limit_minimum
#check CutOverlaps.History.Junction.Witness.Windows.Rows.dimension
#print axioms CutOverlaps.History.Junction.Witness.Windows.Rows.dimension

#check CutOverlaps.History.Junction.Witness.Windows.Alternating.component_joint
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.component_joint
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.source_ac
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.source_ac
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.source_ergodic
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.source_ergodic
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.phases
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.phases
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.row_measure
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.row_measure
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.mass
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.mass
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.condition
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.condition
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.word_bits
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.word_bits
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.bits
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.bits
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.rate
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.rate
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.exponent
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.exponent
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.dimension
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.dimension
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.weighted_bits
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.weighted_bits
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.width_two
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.width_two
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.read_two
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.read_two
#check CutOverlaps.History.Junction.Witness.Windows.entire_active
#print axioms CutOverlaps.History.Junction.Witness.Windows.entire_active
#check CutOverlaps.History.Junction.Witness.Windows.le_entire
#print axioms CutOverlaps.History.Junction.Witness.Windows.le_entire
#check CutOverlaps.History.Junction.Witness.Windows.row_entire
#print axioms CutOverlaps.History.Junction.Witness.Windows.row_entire
#check CutOverlaps.History.Junction.Witness.Windows.entire_price
#print axioms CutOverlaps.History.Junction.Witness.Windows.entire_price
#check CutOverlaps.History.Junction.Witness.Windows.rank_bound
#print axioms CutOverlaps.History.Junction.Witness.Windows.rank_bound
#check CutOverlaps.History.Junction.Witness.Windows.alternatives
#print axioms CutOverlaps.History.Junction.Witness.Windows.alternatives
#check CutOverlaps.History.Junction.Witness.Windows.short_first
#print axioms CutOverlaps.History.Junction.Witness.Windows.short_first
#check CutOverlaps.History.Junction.Witness.Windows.short_second
#print axioms CutOverlaps.History.Junction.Witness.Windows.short_second
#check CutOverlaps.History.Junction.Witness.Windows.line_bound
#print axioms CutOverlaps.History.Junction.Witness.Windows.line_bound
#check CutOverlaps.History.Junction.Witness.Windows.short_single
#print axioms CutOverlaps.History.Junction.Witness.Windows.short_single
#check CutOverlaps.History.Junction.Witness.Windows.short_value
#print axioms CutOverlaps.History.Junction.Witness.Windows.short_value
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.distinct
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.distinct
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.exact_row
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.exact_row
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.exact_window
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.exact_window
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.combine
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.combine
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.total_reading
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.total_reading
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.late_ratio
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.late_ratio
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.high_window
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.high_window
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.reversal
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.reversal

#print CutOverlaps.History.Junction.Witness.Windows.Alternating.collision
#print CutOverlaps.History.Junction.Witness.Windows.Alternating.special
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.live_word
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.live_word
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.digits_unique
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.digits_unique
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.cross
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.cross
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.classification
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.classification
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.later_parameters
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.later_parameters
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.late_free
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.late_free
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.late_unique
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.late_unique
#check CutOverlaps.History.Junction.Witness.Windows.Alternating.unique_minimum
#print axioms CutOverlaps.History.Junction.Witness.Windows.Alternating.unique_minimum

#print CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.Positive
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.Valid
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.averageLength
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.density
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.blend
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.score
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.first
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.second
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.list
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.deleted
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.fraction
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.Long
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.Result
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.Universal
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.input
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.visits
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.letters
#print CutOverlaps.History.Junction.Witness.Windows.Lengths.offsets

#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.words_pos
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.words_pos
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.compare
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.compare
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.long_iff
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.long_iff
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.compare
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.compare
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.read_limits
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.read_limits
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.lower
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.lower
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.point
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.point
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.list_finite
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.list_finite
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.enlarged_bound
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.enlarged_bound
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.compress
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.compress
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.first_attained
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.first_attained
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.on_list
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.on_list
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.second_attained
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.second_attained
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.lower_score
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.lower_score
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.score_limit
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.score_limit
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.minimum
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.minimum
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.runner
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.runner
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.gap
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.gap
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.interval
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.interval
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.identified
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.identified
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.select_row
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.select_row
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.robust
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.robust
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.relative
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Long.relative
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.original
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.original
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.dimension
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.dimension
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.short
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.short
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.short_second
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.Sample.short_second
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.active
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.active
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.mass_eq
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.mass_eq
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.row_eq
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.row_eq
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.exact_rate
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.exact_rate
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.dimension
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.dimension
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.mixture
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.mixture
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.first_exact
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.first_exact
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.sharp
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample.sharp
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.criterion
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.criterion
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.visits_pos
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.visits_pos
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.visits_div_letters
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.visits_div_letters
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.offsets_valid
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.offsets_valid
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.offsets_long
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.offsets_long
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.wide_long
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.wide_long
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.ratio
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.ratio
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.wide
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.wide
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.bits_per_letter
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.bits_per_letter
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.exact_scores
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.exact_scores
#check CutOverlaps.History.Junction.Witness.Windows.Lengths.calibrated
#print axioms CutOverlaps.History.Junction.Witness.Windows.Lengths.calibrated
