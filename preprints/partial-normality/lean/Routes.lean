import Lean.Util.CollectAxioms
import PNSpacing
import PNExceptional
import PNCompact
import PNMantissa
import PNDigits
import PNNoise
import PNLeading
import PNMajorant
import PNSum
import PNQuadratic
import PNWave
import PNShared
import PNLaw
import PNCF
import PNProbability
import PNAddition
import PNEnergy
import PNUniform
import PNPrefix
import PNBands
import PNScale
import PNSlide
import PNTrace
import PNChain
import PNPolynomial
import PNExponential
import PNFactor
import PNBandProduct
import PNUniformTail
import PNShiftBound
import PNSubgaussian
import PNRounded
import PNPaths
import PNHistory
import PNLevelCover
import PNThin
import PNSlopeMass
import PNWaveSlope
import PNLocalPhase
import PNResample
import PNSlopeLaw
import PNJoint
import PNFourierStep

open Lean

/- Walk the constants of every module in this independent build.
Counts include internally generated proof constants. -/
run_cmd do
  let env ← getEnv
  let targets : List Name := [
    `PNSpacing,
    `PNExceptional,
    `PNCompact,
    `PNMantissa,
    `PNDigits,
    `PNNoise,
    `PNLeading,
    `PNMajorant,
    `PNSum,
    `PNQuadratic,
    `PNWave,
    `PNShared,
    `PNLaw,
    `PNCF,
    `PNProbability,
    `PNAddition,
    `PNEnergy,
    `PNUniform,
    `PNPrefix,
    `PNBands,
    `PNScale,
    `PNSlide,
    `PNTrace,
    `PNChain,
    `PNPolynomial,
    `PNExponential,
    `PNFactor,
    `PNBandProduct,
    `PNUniformTail,
    `PNShiftBound,
    `PNSubgaussian,
    `PNRounded,
    `PNPaths,
    `PNHistory,
    `PNLevelCover,
    `PNThin,
    `PNSlopeMass,
    `PNWaveSlope,
    `PNLocalPhase,
    `PNResample,
    `PNSlopeLaw,
    `PNJoint,
    `PNFourierStep
  ]
  let mut state : CollectAxioms.State := {}
  let mut modules := 0
  let mut proofs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if targets.contains mod then
      modules := modules + 1
      let mut count := 0
      for n in data.constNames do
        let some info := env.checked.get.find? n | throwError "missing {n}"
        if info.isUnsafe then throwError "unsafe {n}"
        match info with
        | .axiomInfo _ => throwError "local axiom {n}"
        | .thmInfo _ => count := count + 1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect n).run env).run state
        state := st
      proofs := proofs + count
      logInfo m!"AUDIT {mod} {count} proof constants"
  unless modules == targets.length do throwError "module count {modules}/{targets.length}"
  for a in state.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  logInfo m!"PASS {modules} modules / {proofs} proof constants / {state.axioms}"

#check Normality.sparse_count
#check Normality.visit_rate
#check Normality.budget
#check Normality.sum_budget
#check Normality.visit_union
#check Normality.exceptional
#check Normality.useful_mono
#check Normality.useful_cover
#check Normality.rare
#check Normality.integral_gap
#check Normality.Pair.base_pos
#check Normality.Pair.lower
#check Normality.Pair.upper
#check Normality.Pair.ordered
#check Normality.Pair.ratio
#check Normality.Pair.segment
#check Normality.gap_int
#check Normality.stable
#check Normality.countable_digits
#check Normality.Noise.test_zero
#check Normality.Noise.test_step
#check Normality.Noise.test_continuous
#check Normality.Noise.test_nonneg
#check Normality.Noise.test_mono
#check Normality.Noise.test_exception
#check Normality.detection
#check Normality.Noise.leading
#check Normality.Noise.mixed
#check Normality.Pair.other
#check Normality.Pair.height_identity
#check Normality.Pair.relative_mem
#check Normality.Pair.close_relative
#check Normality.Pair.tall
#check Normality.Pair.shifted
#check Normality.majorant
#check Normality.flag_sum
#check Normality.rectangle
#check Normality.absolute_bound
#check Normality.wave_cont
#check Normality.wave_unit
#check Normality.wave_add
#check Normality.wave_int
#check Normality.wave_fraction
#check Normality.wave_nontrivial
#check Normality.wave_negative
#check Normality.strict_pair
#check Normality.major_cont
#check Normality.major_nn
#check Normality.major_le
#check Normality.major_lt
#check Normality.shared
#check Normality.pair_bound
#check Normality.DigitCF.loss
#check Normality.cf_bound
#check Normality.fourier_le
#check Normality.fourier_neg
#check Normality.Digits.recursion
#check Normality.translated.bound
#check Normality.square_identity
#check Normality.weyl_energy
#check Normality.Pair.difference
#check Normality.uniform_weyl
#check Normality.coarse_cells
#check Normality.weights
#check Normality.packet
#check Normality.power_cross
#check Normality.crossover
#check Normality.shifted_grid
#check Normality.trace_join
#check Normality.err_join
#check Normality.err_trivial
#check Normality.inside
#check Normality.join_estimate
#check Normality.reset
#check Normality.path_bound
#check Normality.unchanged
#check Normality.read_tail
#check Normality.Deviation.exp_step
#check Normality.Deviation.exp_product
#check Normality.Deviation.markov
#check Normality.Deviation.Series.row_le
#check Normality.Deviation.Series.row_cont
#check Normality.Deviation.Series.density_cont
#check Normality.Deviation.Series.bounded
#check Normality.Deviation.Series.density_int
#check Normality.Deviation.Series.twisted_int
#check Normality.Deviation.Series.split_row
#check Normality.Deviation.Series.recurrence
#check Normality.Deviation.Series.unweighted
#check Normality.Deviation.Series.extreme
#check Normality.Deviation.Series.pos_all
#check Normality.Deviation.Series.step_error
#check Normality.Deviation.Series.high
#check Normality.Deviation.Series.deviation
#check Normality.Deviation.Series.integral_bound
#check Normality.Deviation.Series.tail_bound
#check Normality.Deviation.Series.remove_prefix
#check Normality.Deviation.Series.effective_rate
#check Normality.Deviation.Series.effective_cost
#check Normality.Deviation.Series.gaussian
#check Normality.Deviation.Series.freq_geometric
#check Normality.Deviation.Series.power_profile
#check Normality.Deviation.Series.power_tail
#check Normality.Noise.center_le
#check Normality.Noise.center_root
#check Normality.Noise.rem_bound
#check Normality.Noise.center_good
#check Normality.Noise.next_center
#check Normality.Noise.weight_nn
#check Normality.Noise.paired
#check Normality.Noise.step_index
#check Normality.Noise.weight_sum
#check Normality.Noise.score_nonneg
#check Normality.Noise.score_zero
#check Normality.Noise.score_step
#check Normality.Noise.level_cover
#check Normality.Noise.thin
#check Normality.Noise.exponential_cover
#check Normality.Noise.test_le
#check Normality.Noise.first_moment
#check Normality.Noise.slope_average
#check Normality.wave_lip
#check Normality.compare_wave
#check Normality.wave_scale_fract
#check Normality.periodic_test
#check Normality.scaled_cf
#check Normality.LocalPhase.factor_norm
#check Normality.LocalPhase.signal_le
#check Normality.LocalPhase.signal_cont
#check Normality.LocalPhase.shifted_int
#check Normality.LocalPhase.tangent_int
#check Normality.LocalPhase.tangent_error
#check Normality.LocalPhase.affine_mean
#check Normality.LocalPhase.exchange
#check Normality.LocalPhase.response_cont
#check Normality.LocalPhase.response_le
#check Normality.LocalPhase.resample
#check Normality.LocalPhase.size_cont
#check Normality.LocalPhase.slope_meas
#check Normality.LocalPhase.size_int
#check Normality.LocalPhase.finite_law
#check Normality.LocalPhase.inside
#check Normality.LocalPhase.integrate_law
#check Normality.LocalPhase.prod_resp
#check Normality.LocalPhase.prod_signal
#check Normality.LocalPhase.comparison
#check Normality.LocalPhase.fourier_step
#print axioms Normality.visit_rate
#print axioms Normality.exceptional
#print axioms Normality.rare
#print axioms Normality.Pair.segment
#print axioms Normality.stable
#print axioms Normality.Noise.test_exception
#print axioms Normality.detection
#print axioms Normality.Noise.mixed
#print axioms Normality.Pair.height_identity
#print axioms Normality.Pair.close_relative
#print axioms Normality.majorant
#print axioms Normality.rectangle
#print axioms Normality.absolute_bound
#print axioms Normality.shared
#print axioms Normality.pair_bound
#print axioms Normality.cf_bound
#print axioms Normality.Digits.recursion
#print axioms Normality.translated.bound
#print axioms Normality.weyl_energy
#print axioms Normality.uniform_weyl
#print axioms Normality.coarse_cells
#print axioms Normality.weights
#print axioms Normality.packet
#print axioms Normality.crossover
#print axioms Normality.shifted_grid
#print axioms Normality.inside
#print axioms Normality.reset
#print axioms Normality.path_bound
#print axioms Normality.unchanged
#print axioms Normality.read_tail
#print axioms Normality.Deviation.exp_product
#print axioms Normality.Deviation.markov
#print axioms Normality.Deviation.Series.recurrence
#print axioms Normality.Deviation.Series.high
#print axioms Normality.Deviation.Series.tail_bound
#print axioms Normality.Deviation.Series.gaussian
#print axioms Normality.Deviation.Series.power_tail
#print axioms Normality.Noise.paired
#print axioms Normality.Noise.weight_sum
#print axioms Normality.Noise.level_cover
#print axioms Normality.Noise.exponential_cover
#print axioms Normality.Noise.slope_average
#print axioms Normality.scaled_cf
#print axioms Normality.LocalPhase.resample
#print axioms Normality.LocalPhase.integrate_law
#print axioms Normality.LocalPhase.comparison
#print axioms Normality.LocalPhase.fourier_step
