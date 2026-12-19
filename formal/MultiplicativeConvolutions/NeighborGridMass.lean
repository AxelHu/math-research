import MultiplicativeConvolutions.ExactCellDecay
import MultiplicativeConvolutions.NeighborEntropyBudget
/-! Over the bounded scalar grid, the ball at a cell's scale meets only five neighbouring labels, and each label is counted no more than five times. -/
noncomputable section
namespace MultiplicativeConvolutions.NeighborGridMass
open Set MeasureTheory Filter Topology Metric
open MultiplicativeConvolutions.EntropyPopularEvents MultiplicativeConvolutions.ExactCellDecay
open MultiplicativeConvolutions.FiniteGridObservationEntropy MultiplicativeConvolutions.OriginalGridEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy MultiplicativeConvolutions.NeighborEntropyBudget
open DiagonalDimension
open scoped Classical ENNReal
def neighbours {K : ℕ} (i : GridCoordinate K):=Finset.univ.filter (fun j : GridCoordinate K=>|j.val-i.val|≤2)
theorem neighbours_mem {K : ℕ} (i j : GridCoordinate K) : j∈neighbours i ↔ |j.val-i.val|≤2:=by simp [neighbours]
theorem neighbours_symm {K : ℕ} (i j : GridCoordinate K) : j∈neighbours i ↔ i∈neighbours j:=by rw [neighbours_mem,neighbours_mem,abs_sub_comm]
theorem neighbours_card {K : ℕ} (i : GridCoordinate K) : (neighbours i).card≤5:=by
  have hsub : Set.MapsTo (fun j : GridCoordinate K=>j.val) (neighbours i:Set (GridCoordinate K)) (Finset.Icc (i.val-2) (i.val+2):Finset ℤ):=by
    intro j hj
    have h:=abs_le.mp ((neighbours_mem i j).mp hj)
    change j.val∈Finset.Icc (i.val-2) (i.val+2)
    exact Finset.mem_Icc.mpr (by omega)
  have hh:=Finset.card_le_card_of_injOn _ hsub Subtype.val_injective.injOn
  rw [Int.card_Icc] at hh
  omega
def nearMass {K : ℕ} (p : GridCoordinate K→ℝ) (i : GridCoordinate K):=∑ j∈neighbours i,p j
theorem total {K : ℕ} (p : GridCoordinate K→ℝ) (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1) : (∑ i,nearMass p i)≤5:=by
  unfold nearMass neighbours
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j,(neighbours j).card • p j:=by
      apply Finset.sum_congr rfl
      intro j _
      rw [←Finset.sum_const]
      unfold neighbours
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun i _=>by rw [abs_sub_comm])
    _ ≤ ∑ j,5*p j:=Finset.sum_le_sum (fun j _=>by rw [nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (by exact_mod_cast neighbours_card j) (hp j))
    _ = 5:=by rw [←Finset.mul_sum,hm,mul_one]
theorem label_ball (μ : Measure ℝ) [IsProbabilityMeasure μ] (B : ℕ) (hB : ∀ᵐ x ∂μ,|x|≤(B:ℝ)) (t : ℝ)
    {x : ℝ} (hx : |x|≤(B:ℝ)) : μ.real (ball x (Real.exp (-t)))≤nearMass (obsWeight μ (scalarGrid B t)) (scalarGrid B t x):=by
  let f:=scalarGrid B t
  have hm : Measurable f:=(measurable_of_countable (clipCoordinate _)).comp (Int.measurable_floor.comp (measurable_const.mul measurable_id))
  change _≤∑ j∈neighbours (f x),obsWeight μ f j
  rw [←real_label_mass μ f hm]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hB] with y hy hz
  change |y-x|<Real.exp (-t) at hz
  change f y∈neighbours (f x)
  rw [neighbours_mem]
  dsimp only [f]
  rw [scalarGrid_value B t hy,scalarGrid_value B t hx]
  have hs : |Real.exp t*y-Real.exp t*x|<1:=by
    rw [←mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_neg,←one_div] at hz
    simpa only [mul_comm] using (lt_div_iff₀ (Real.exp_pos _)).mp hz
  have h1:=Int.floor_le (Real.exp t*y)
  have h2:=Int.floor_le (Real.exp t*x)
  have h3:=Int.lt_floor_add_one (Real.exp t*y)
  have h4:=Int.lt_floor_add_one (Real.exp t*x)
  have h5:=abs_lt.mp hs
  exact abs_le.mpr ⟨by exact_mod_cast (by linarith : (-2:ℝ)≤(⌊Real.exp t*y⌋:ℝ)-(⌊Real.exp t*x⌋:ℝ)),
    by exact_mod_cast (by linarith : (⌊Real.exp t*y⌋:ℝ)-(⌊Real.exp t*x⌋:ℝ)≤2)⟩
theorem eventual_good (μ : Measure ℝ) [IsProbabilityMeasure μ] (B : ℕ) (hB : ∀ᵐ x ∂μ,|x|≤(B:ℝ)) {d v : ℝ} (hdv : d<v)
    (h : ∀ᵐ x ∂μ,Tendsto (localSlope μ x) (𝓝[>] 0) (𝓝 d)) :
    ∀ᵐ x ∂μ,∀ᶠ t : ℝ in atTop,scalarGrid B t x∉bad (nearMass (obsWeight μ (scalarGrid B t))) (v*t):=by
  filter_upwards [h,hB,Measure.support_mem_ae (μ:=μ)] with x hloc hx hs
  have hT : Tendsto (fun t : ℝ=>Real.exp (-t)) atTop (𝓝[>] 0):=Real.tendsto_exp_atBot_nhdsGT.comp tendsto_neg_atTop_atBot
  filter_upwards [(hloc.comp hT).eventually_lt_const hdv,eventually_gt_atTop (0:ℝ)] with t hsmall ht
  change Real.log (μ.real (ball x (Real.exp (-t))))/Real.log (Real.exp (-t))<v at hsmall
  rw [Real.log_exp,div_lt_iff_of_neg (neg_lt_zero.mpr ht)] at hsmall
  have hball : Real.exp (-(v*t))<μ.real (ball x (Real.exp (-t))):=
    (Real.lt_log_iff_exp_lt (real_ball_pos (ν:=μ) hs (Real.exp_pos _))).mp (by linarith only [hsmall,mul_neg v t])
  exact fun hb=>(not_lt_of_ge (hball.le.trans (label_ball μ B hB t hx))) (Finset.mem_filter.mp hb).2
end MultiplicativeConvolutions.NeighborGridMass
