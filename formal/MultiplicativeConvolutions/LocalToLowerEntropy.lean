import MultiplicativeConvolutions.ExactCellDecay
/-! The constant a.e. local dimension of a compactly supported scalar law is at most its original all-real-scale lower grid entropy dimension. The argument selects low-entropy real scales, not a convenient integer subsequence. -/
noncomputable section
namespace MultiplicativeConvolutions.LocalToLowerEntropy
open Set MeasureTheory Filter Topology Metric
open MultiplicativeConvolutions.EntropyPopularEvents MultiplicativeConvolutions.PopularEntropyCells MultiplicativeConvolutions.ExactCellDecay
open MultiplicativeConvolutions.ScalarEntropyDimension MultiplicativeConvolutions.OriginalGridEntropy
open MultiplicativeConvolutions.FiniteGridObservationEntropy MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.IntegerGridMarginal MultiplicativeConvolutions.ShiftAveragedEntropyContinuity
open DiagonalDimension
open scoped Classical ENNReal
theorem local_le_lower (μ : Measure ℝ) [IsProbabilityMeasure μ] (B : ℕ) (hB : ∀ᵐ x ∂μ,|x|≤(B:ℝ))
    {d : ℝ} (hd : ∀ᵐ x ∂μ,Tendsto (localSlope μ x) (𝓝[>] 0) (𝓝 d)) : d≤lowerDimension μ:=by
  let L:=Real.log (4*(B:ℝ)+3)
  have upper : (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·) (fun t=>integerEntropy μ t/t):=by
    apply isBoundedUnder_of_eventually_le (a:=1+|L|)
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    rw [true_marginal_grid μ B hB t]
    apply (div_le_iff₀ (by linarith : 0<t)).mpr
    have hm:=marginal_upper μ B (by linarith : 0≤t)
    change marginalEntropy μ B t≤t+L at hm
    nlinarith only [hm,le_abs_self L,mul_nonneg (abs_nonneg L) (sub_nonneg.mpr ht)]
  have hs : 0≤lowerDimension μ:=by
    apply le_liminf_of_le upper.isCobounded_ge
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    rw [true_marginal_grid μ B hB t]
    exact div_nonneg (obsEntropy_nonnegative μ _) ht.le
  by_contra! hbad
  obtain ⟨a,ha,had⟩:=exists_between hbad
  obtain ⟨v,hav,hvd⟩:=exists_between had
  have hp : 0<v:=(hs.trans_lt ha).trans hav
  have hlow:=frequently_lt_of_liminf_lt upper.isCobounded_ge ha
  choose t ht hh using fun n : ℕ=>frequently_atTop.mp hlow ((n:ℝ)+1)
  have hT : Tendsto t atTop atTop:=tendsto_atTop_mono (fun n=>(by linarith only [ht n] : (n:ℝ)≤t n)) tendsto_natCast_atTop_atTop
  have htpos (n) : 0<t n:=by linarith only [ht n,Nat.cast_nonneg (α:=ℝ) n]
  let T (n : ℕ):=popular (obsWeight μ (scalarGrid B (t n))) (v*t n)
  let S (n : ℕ):=(scalarGrid B (t n)) ⁻¹' (T n:Set _)
  have hm (n) : Measurable (scalarGrid B (t n)) :=
    (measurable_of_countable (clipCoordinate _)).comp (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  have hmS (n) : MeasurableSet (S n):=(hm n) (T n).measurableSet
  have hmass (n) : ENNReal.ofReal (1-a/v)≤μ (S n):=by
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
    have H:=popular_mass μ _ (hm n) (mul_pos hp (htpos n))
    have hn:=hh n
    change integerEntropy μ (t n)/t n<a at hn
    rw [true_marginal_grid μ B hB] at hn
    have hratio : marginalEntropy μ B (t n)/(v*t n)≤a/v:=by
      rw [mul_comm v (t n),←div_div]
      exact div_le_div_of_nonneg_right hn.le hp.le
    exact (sub_le_sub_left hratio 1).trans H
  have hes : ∀ᵐ x ∂μ,∀ᶠ n in atTop,x∉S n:=(escape μ B hB hvd hd).mono (fun x hx=>hT hx)
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ((div_lt_one hp).mpr hav))).ne' (no_eventual_escape μ S hmS hmass hes)
end MultiplicativeConvolutions.LocalToLowerEntropy
