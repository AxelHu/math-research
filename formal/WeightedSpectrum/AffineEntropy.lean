import WeightedSpectrum.AffineMass

/-! Dyadic Rényi entropy and the spatial upper bound at q = 1/17.
This argument uses the stationarity equation on real Borel sets and
no dimension formula for ergodic laws. -/

noncomputable section
namespace WeightedSpectrum.Affine
open MeasureTheory Filter
open scoped Topology

def bits (x : ℝ) : ℝ := Real.log x / Real.log 2

def renyi (μ : Measure ℝ) (t : ℕ) : ℝ := bits (powerSum μ t) / (1 - (17 : ℝ)⁻¹)

def upperDimension (μ : Measure ℝ) : ℝ := limsup (fun t : ℕ => renyi μ t / t) atTop

theorem log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem renyi_as_power (μ : Measure ℝ) (t : ℕ) :
    renyi μ t = Real.log ((powerSum μ t)^17) / (16 * Real.log 2) := by
  rw [renyi, bits, Real.log_pow]
  norm_num
  ring

theorem log_linear_over_n :
    Tendsto (fun n : ℕ => Real.log (2 * (n : ℝ) + 1) / n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have hm := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 2
  have hp := hl.mul hm
  rw [zero_mul] at hp
  refine hp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  change Real.log (2*(n : ℝ)+1) / (2*(n : ℝ)+1) * (2 + 1/(n : ℝ)) = _
  field_simp

namespace System
variable (S : System)

def majorant (t : ℕ) : ℝ :=
  11/16 + ((16 * Real.log 4 + 11 * Real.log S.b) / t +
    66 * (Real.log (2 * (t : ℝ)+1) / t)) / (16 * Real.log 2)

theorem majorant_limit : Tendsto S.majorant atTop (𝓝 (11/16)) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat
    (16 * Real.log 4 + 11 * Real.log S.b)).add
    (log_linear_over_n.const_mul 66)).div_const (16 * Real.log 2)
  simpa only [mul_zero, add_zero, zero_div, majorant] using h.const_add (11/16)

variable {S} {α : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem Stationary.renyi_nonneg (h : S.Stationary α μ) (t : ℕ) :
    0 ≤ renyi μ t := by
  have hu := root_sum_le (A := bins t) (P := dyadic μ t) (fun _ _ => measureReal_nonneg)
  rw [h.cell_sum, root, Real.one_rpow] at hu
  exact div_nonneg (div_nonneg (Real.log_nonneg hu) log_pos.le) (by norm_num)

theorem Stationary.entropy_bound (h : S.Stationary α μ) (hα : 0 ≤ α)
    (hβ : α ≤ 1) (test : S.UpperTest α) {t : ℕ} (ht : 0 < t) :
    renyi μ t / t ≤ S.majorant t := by
  have hb := S.b_real
  have hp := countBound_pos t
  have hlog := Real.log_le_log (pow_pos (h.powerSum_pos t) _)
    (h.powerSum_bound hα hβ test t)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow (countBound t),
    Real.log_pow (4 * countBound t), Real.log_mul (by norm_num) hp.ne',
    Real.log_pow (S.b * (2 : ℝ)^t), Real.log_mul hb.ne' (by positivity), Real.log_pow 2,
    countBound, Real.log_pow (2 * (t : ℝ) + 1)] at hlog
  rw [renyi_as_power, majorant]
  have htwo := log_pos
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  field_simp
  push_cast at hlog
  rw [mul_comm 2 (t : ℝ)] at hlog
  linarith only [hlog]

theorem Stationary.dimension_bound (h : S.Stationary α μ) (hα : 0 ≤ α)
    (hβ : α ≤ 1) (test : S.UpperTest α) :
    upperDimension μ ≤ 11/16 := by
  have he : (fun t : ℕ => renyi μ t / t) ≤ᶠ[atTop] S.majorant := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with t ht
    exact h.entropy_bound hα hβ test ht
  have hl := isCoboundedUnder_le_of_le (atTop : Filter ℕ)
    (f := fun t : ℕ => renyi μ t / t) (x := 0)
    (fun t => div_nonneg (h.renyi_nonneg t) (Nat.cast_nonneg t))
  exact (limsup_le_limsup he hl S.majorant_limit.isBoundedUnder_le).trans_eq
    S.majorant_limit.limsup_eq

end System

theorem Example.spatial_upper {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : Example.model.Stationary Example.α μ) : upperDimension μ ≤ 11/16 :=
  h.dimension_bound Example.positive.le Example.small.le Example.upper

end WeightedSpectrum.Affine
