import WeightedSpectrum.FourMass

/-! Upper spatial dimension at order 1/17. The overshoot costs
a constant, the two count labels cost logarithmically many bits. -/

noncomputable section
namespace WeightedSpectrum.Four.System
open MeasureTheory Filter
open scoped Topology
open Affine (bins dyadic root root_sum_le powerSum renyi upperDimension
  renyi_as_power log_pos log_linear_over_n)
variable (S : System)

def constantLoss : ℝ :=
  34 * Real.log ((S.extent : ℝ)+1) + 16 * Real.log 4 + 14 * Real.log S.b

def majorant (t : ℕ) : ℝ :=
  7/8 + (S.constantLoss / t +
    34 * (Real.log (2 * (t : ℝ)+1) / t)) / (16 * Real.log 2)

theorem majorant_limit : Tendsto S.majorant atTop (𝓝 (7/8)) := by
  have h := ((tendsto_const_div_atTop_nhds_zero_nat S.constantLoss).add
    (log_linear_over_n.const_mul 34)).div_const (16 * Real.log 2)
  simpa only [mul_zero, add_zero, zero_div, majorant] using h.const_add (7/8)

variable {S} {p : Law} {C : Costs S} {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem Stationary.renyi_nonneg (h : S.Stationary p μ) (t : ℕ) :
    0 ≤ renyi μ t := by
  have hu := root_sum_le (A := bins t) (P := dyadic μ t) (fun _ _ => measureReal_nonneg)
  rw [h.cell_sum, root, Real.one_rpow] at hu
  exact div_nonneg (div_nonneg (Real.log_nonneg hu) log_pos.le) (by norm_num)

theorem Stationary.entropy_bound (h : S.Stationary p μ) (test : C.Test p)
    {t : ℕ} (ht : 0 < t) : renyi μ t / t ≤ S.majorant t := by
  have hb := S.b_pos
  have hp := S.countBound_pos t
  have hlog := Real.log_le_log (pow_pos (h.powerSum_pos t) _)
    (h.powerSum_bound test t)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow (S.countBound t), Real.log_pow 4,
    Real.log_pow (S.b * (2 : ℝ)^t), Real.log_mul hb.ne' (by positivity), Real.log_pow 2,
    countBound, Real.log_mul (by positivity) (by positivity),
    Real.log_pow ((S.extent : ℝ)+1), Real.log_pow (2 * (t : ℝ)+1)] at hlog
  rw [renyi_as_power, majorant, constantLoss]
  have htwo := log_pos
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  field_simp
  push_cast at hlog
  rw [mul_comm 2 (t : ℝ)] at hlog
  linarith only [hlog]

theorem Stationary.dimension_bound (h : S.Stationary p μ) (test : C.Test p) :
    upperDimension μ ≤ 7/8 := by
  have he : (fun t : ℕ => renyi μ t / t) ≤ᶠ[atTop] S.majorant := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with t ht
    exact h.entropy_bound test ht
  have hl := isCoboundedUnder_le_of_le (atTop : Filter ℕ)
    (f := fun t : ℕ => renyi μ t / t) (x := 0)
    (fun t => div_nonneg (h.renyi_nonneg t) (Nat.cast_nonneg t))
  exact (limsup_le_limsup he hl S.majorant_limit.isBoundedUnder_le).trans_eq
    S.majorant_limit.limsup_eq

end WeightedSpectrum.Four.System
