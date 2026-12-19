import MultiplicativeConvolutions.EntropyPopularEvents
import DiagonalDimension.Dilate
/-! A grid cell containing a supported point has no more mass than the corresponding open ball. Where the lower local exponent exceeds v, the point therefore eventually avoids all cells of mass at least exp(-vt). -/
noncomputable section
namespace MultiplicativeConvolutions.ExactCellDecay
open Set MeasureTheory Filter Topology Metric
open MultiplicativeConvolutions.EntropyPopularEvents MultiplicativeConvolutions.PopularEntropyCells
open MultiplicativeConvolutions.ScalarEntropyDimension MultiplicativeConvolutions.OriginalGridEntropy
open MultiplicativeConvolutions.FiniteGridObservationEntropy MultiplicativeConvolutions.OriginalClockBlockEntropy
open DiagonalDimension
open scoped Classical ENNReal
theorem scalarGrid_value (B : ℕ) (t : ℝ) {x : ℝ} (hx : |x|≤(B:ℝ)) : (scalarGrid B t x).val=⌊Real.exp t*x⌋:=by
  apply clipCoordinate_of_mem
  have hz : |Real.exp t*x|≤(radius B t:ℝ):=by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans
      ((by nlinarith only [mul_nonneg (Real.exp_pos t).le (Nat.cast_nonneg (α:=ℝ) B)] : Real.exp t*(B:ℝ)≤2*Real.exp t*(B:ℝ)).trans (radius_bound B t))
  exact ⟨Int.le_floor.mpr (by exact_mod_cast (abs_le.mp hz).1),
    (Int.floor_le_floor (show Real.exp t*x≤((radius B t:ℤ):ℝ) by exact_mod_cast (abs_le.mp hz).2)).trans_eq (by simp)⟩
theorem grid_mass_le_ball (μ : Measure ℝ) [IsProbabilityMeasure μ] (B : ℕ) (hB : ∀ᵐ x ∂μ,|x|≤(B:ℝ)) (t : ℝ)
    {x : ℝ} (hx : |x|≤(B:ℝ)) : obsWeight μ (scalarGrid B t) (scalarGrid B t x)≤μ.real (ball x (Real.exp (-t))):=by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hB] with y hy hxy
  change scalarGrid B t y=scalarGrid B t x at hxy
  have he:=congrArg Subtype.val hxy
  rw [scalarGrid_value B t hy,scalarGrid_value B t hx] at he
  have hlt:=Int.abs_sub_lt_one_of_floor_eq_floor he
  rw [←mul_sub,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm] at hlt
  change |y-x|<Real.exp (-t)
  rw [Real.exp_neg,←one_div]
  exact (lt_div_iff₀ (Real.exp_pos _)).mpr hlt
theorem escape (μ : Measure ℝ) [IsProbabilityMeasure μ] (B : ℕ) (hB : ∀ᵐ x ∂μ,|x|≤(B:ℝ)) {d v : ℝ} (hvd : v<d)
    (h : ∀ᵐ x ∂μ,Tendsto (localSlope μ x) (𝓝[>] 0) (𝓝 d)) :
    ∀ᵐ x ∂μ,∀ᶠ t : ℝ in atTop,scalarGrid B t x∉popular (obsWeight μ (scalarGrid B t)) (v*t):=by
  filter_upwards [h,hB,Measure.support_mem_ae (μ:=μ)] with x hloc hx hs
  have hT : Tendsto (fun t : ℝ=>Real.exp (-t)) atTop (𝓝[>] 0):=Real.tendsto_exp_atBot_nhdsGT.comp tendsto_neg_atTop_atBot
  filter_upwards [(hloc.comp hT).eventually_const_lt hvd,eventually_gt_atTop (0:ℝ)] with t hsmall ht
  change v < Real.log (μ.real (ball x (Real.exp (-t))))/Real.log (Real.exp (-t)) at hsmall
  rw [Real.log_exp,lt_div_iff_of_neg (neg_lt_zero.mpr ht)] at hsmall
  have hlt : μ.real (ball x (Real.exp (-t)))<Real.exp (-(v*t)):=
    (Real.log_lt_iff_lt_exp (real_ball_pos (ν:=μ) hs (Real.exp_pos _))).mp (by linarith only [hsmall,mul_neg v t])
  exact fun hm=>(not_lt_of_ge (Finset.mem_filter.mp hm).2) ((grid_mass_le_ball μ B hB t hx).trans_lt hlt)
end MultiplicativeConvolutions.ExactCellDecay
