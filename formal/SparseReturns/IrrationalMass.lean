import SparseReturns.Grid

/-!
# Irrational mass survives removal of bounded denominators

All preimages of the cut are retained as integers in the lifted model.
-/

open Real MeasureTheory Filter Topology TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

def irr : Set ℝ :=
  {x | ∀ d : ℕ, 0 < d → ¬ IntegralReal (d*x)}

def far (b : ℕ) (T : ℝ) : Set ℝ :=
  (⋃ d : {d : ℕ // 0 < d ∧ d < 2^b}, gridNear T d.val)ᶜ

theorem far_mono (b : ℕ) : Monotone (far b) := by
  intro T T' h x hx hu
  obtain ⟨d,a,ha⟩ := Set.mem_iUnion.mp hu
  exact hx (Set.mem_iUnion.mpr ⟨d,a,ha.trans
    (exp_le_exp.mpr (by linarith [exp_le_exp.mpr h]))⟩)

theorem apart {z : ℝ} (hz : ¬ IntegralReal z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℤ, δ ≤ |z-a| := by
  have h₁ : (⌊z⌋:ℝ) < z :=
    lt_of_le_of_ne (Int.floor_le z) (fun h => hz ⟨⌊z⌋,h.symm⟩)
  have h₂ := Int.lt_floor_add_one z
  refine ⟨min (z-⌊z⌋) (⌊z⌋+1-z), lt_min (by linarith) (by linarith),?_⟩
  intro a
  rcases le_or_gt a ⌊z⌋ with h|h
  · have hu : (a:ℝ) ≤ ⌊z⌋ := by exact_mod_cast h
    exact (min_le_left _ _).trans ((by linarith : z-⌊z⌋ ≤ z-a).trans (le_abs_self _))
  · have hu : (⌊z⌋:ℝ)+1 ≤ a := by exact_mod_cast (show ⌊z⌋+1 ≤ a by omega)
    exact (min_le_right _ _).trans
      ((by linarith : (⌊z⌋:ℝ)+1-z ≤ -(z-a)).trans (neg_le_abs _))

theorem irr_far (b : ℕ) : irr ⊆ ⋃ T : ℝ, far b T := by
  intro x hx
  have ht : Tendsto (fun t : ℝ => exp (-5*exp t)) atTop (𝓝 0) := by
    have h := tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_exp_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 5))
    simpa [Function.comp_def] using h
  have hf : {d : ℕ | 0 < d ∧ d < 2^b}.Finite :=
    (Set.finite_Iio (2^b)).subset (fun _ h => h.2)
  have hp : ∀ᶠ T : ℝ in atTop, ∀ d ∈ {d : ℕ | 0 < d ∧ d < 2^b}, x ∉ gridNear T d := by
    rw [Filter.eventually_all_finite hf]
    intro d hd
    obtain ⟨δ,hδ,ha⟩ := apart (hx d hd.1)
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with T hT
    rintro ⟨a,he⟩
    exact (not_lt.mpr ((ha a).trans he)) hT
  obtain ⟨T,hT⟩ := hp.exists
  refine Set.mem_iUnion.mpr ⟨T,?_⟩
  intro hu
  obtain ⟨d,hd⟩ := Set.mem_iUnion.mp hu
  exact hT d.val d.property hd

theorem far_mass {μ : Measure ℝ} [IsProbabilityMeasure μ] (b : ℕ) {p : ℝ}
    (hp : p < μ.real irr) : ∀ᶠ T in atTop, p < μ.real (far b T) := by
  have h : Tendsto (fun T => μ.real (far b T)) atTop (𝓝 (μ.real (⋃ T, far b T))) :=
    (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
      (tendsto_measure_iUnion_atTop (μ := μ) (far_mono b))
  exact h.eventually_const_lt (hp.trans_le (measureReal_mono (irr_far b)))

theorem gridNear_measurable (T : ℝ) (k : ℕ) : MeasurableSet (gridNear T k) := by
  simp only [gridNear, Set.setOf_exists]
  refine MeasurableSet.iUnion fun a => ?_
  have hc : Continuous (fun x : ℝ => |k*x-a|) :=
    ((continuous_const.mul continuous_id).sub continuous_const).abs
  exact measurableSet_le hc.measurable measurable_const

theorem surviving_mass {μ : Measure ℝ} [IsProbabilityMeasure μ] (b : ℕ)
    {t : ℕ → ℝ} {k : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (hc : Tendsto (fun j => μ.real (gridNear (t j) (k j))) atTop (𝓝 1))
    {p : ℝ} (hp : p < μ.real irr) :
    ∀ᶠ j in atTop, p ≤ μ.real (awaySmall (t j) (k j) b) := by
  let q := (p+μ.real irr)/2
  have hpq : p < q := by unfold q; linarith
  have hq : q < μ.real irr := by unfold q; linarith
  filter_upwards [ht.eventually (far_mass b hq),
    hc.eventually_const_lt (by linarith : 1+p-q < 1)] with j hj hu
  have hd := le_measureReal_diff (μ := μ) (s₁ := far b (t j))
    (s₂ := (gridNear (t j) (k j))ᶜ)
  have he : far b (t j) \ (gridNear (t j) (k j))ᶜ = awaySmall (t j) (k j) b := by
    unfold far awaySmall
    ext
    simp only [Set.mem_diff, Set.mem_compl_iff, not_not, and_comm]
  rw [he,measureReal_compl (gridNear_measurable _ _),probReal_univ] at hd
  linarith

end
end SparseReturns
