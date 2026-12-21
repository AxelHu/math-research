import FlatEndpoints.Radix

/-! An injective residue code bounds the limiting output against
nonnegative continuous tests. The grid comparison is proved by integration. -/

noncomputable section

open Filter Topology MeasureTheory Finset

namespace FlatEndpoints.Radix

variable {A : Type*} [Fintype A] {n : ℕ} {u : A → ℕ}

/-- Equal masses on the residues of the truncated output. -/
def test (n : ℕ) (u : A → ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ a, f ((u a % n : ℕ) / (n : ℝ))) / Fintype.card A

theorem compare_grid {C : ℝ} (hc : 0 ≤ C) (hn : 0 < n) (h : Faithful n u)
    (hsize : (n : ℝ) ≤ C * Fintype.card A) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    test n u f ≤ C * ((∑ i ∈ range n, f (i / (n : ℝ))) / n) := by
  let r := fun a ↦ u a % n
  let w := fun i : ℕ ↦ f (i / (n : ℝ))
  have hr : univ.image r ⊆ range n := by
    intro i hi
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.mod_lt _ hn)
  have hs : ∑ a, w (r a) ≤ ∑ i ∈ range n, w i := by
    rw [← sum_image (s := univ) (f := w) (g := r) (Function.Injective.injOn h)]
    exact sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ ↦ hf _)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < (Fintype.card A : ℝ) := pos_of_mul_pos_right (hn'.trans_le hsize) hc
  change (∑ a, w (r a)) / (Fintype.card A : ℝ) ≤ C * ((∑ i ∈ range n, w i) / n)
  rw [← mul_div_assoc, div_le_div_iff₀ ha hn']
  calc
    _ ≤ (∑ i ∈ range n, w i) * n := mul_le_mul_of_nonneg_right hs hn'.le
    _ ≤ (∑ i ∈ range n, w i) * (C * Fintype.card A) :=
      mul_le_mul_of_nonneg_left hsize (sum_nonneg fun _ _ ↦ hf _)
    _ = _ := by ring

theorem grid_upper {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∑ i ∈ range n, f (i / (n : ℝ))) / n ≤
      (∫ x in (0 : ℝ)..1, f x) + ε := by
  have huc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp huc ε he
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hd)] with n hn hnδ
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  let p (i : ℕ) := (i : ℝ) / n
  let g (x : ℝ) := f x + ε
  have hg : Continuous g := hf.add continuous_const
  have total := intervalIntegral.sum_integral_adjacent_intervals
    (μ := volume) (a := p) (n := n) (fun _ _ ↦ hg.intervalIntegrable _ _)
  have start : p 0 = 0 := by simp [p]
  have stop : p n = 1 := by simp [p, hp.ne']
  rw [start, stop] at total
  have expand : (∫ x in (0 : ℝ)..1, g x) = (∫ x in (0 : ℝ)..1, f x) + ε := by
    unfold g
    rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
    simp
  rw [← expand, ← total, sum_div]
  apply sum_le_sum
  intro i hi
  have hstep : p (i+1) = p i + 1 / n := by simp [p, add_div]
  have hle : p i ≤ p (i+1) := by rw [hstep]; exact le_add_of_nonneg_right (by positivity)
  have hi0 : 0 ≤ p i := by unfold p; positivity
  have hi1 : p (i+1) ≤ 1 := by
    apply (div_le_one hp).mpr
    exact_mod_cast (mem_range.mp hi : i < n)
  have bound : ∀ x ∈ Set.Icc (p i) (p (i+1)), f (p i) ≤ g x := by
    intro x hx
    have hd' : dist (p i) x < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1)]
      linarith [hx.2]
    have hl := hu _ ⟨hi0, hle.trans hi1⟩ x ⟨hi0.trans hx.1, hx.2.trans hi1⟩ hd'
    rw [Real.dist_eq] at hl
    unfold g
    linarith [(abs_lt.mp hl).2]
  have hm := intervalIntegral.integral_mono_on (μ := volume) hle
    (continuous_const.intervalIntegrable _ _) (hg.intervalIntegrable _ _) bound
  rw [intervalIntegral.integral_const, smul_eq_mul, hstep] at hm
  rw [hstep]
  change f (p i) / n ≤ _
  convert hm using 1
  ring

theorem limit_test {C L : ℝ} (hc : 0 < C) {f : ℝ → ℝ} (hf : Continuous f)
    (hpos : ∀ x, 0 ≤ f x) {A : ℕ → Type*} [∀ i, Fintype (A i)]
    {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) (u : ∀ i, A i → ℕ)
    (hu : ∀ i, Faithful (q i) (u i))
    (hsize : ∀ i, (q i : ℝ) ≤ C * Fintype.card (A i))
    (hlimit : Tendsto (fun i ↦ test (q i) (u i) f) atTop (𝓝 L)) :
    L ≤ C * ∫ x in (0 : ℝ)..1, f x := by
  apply le_of_forall_pos_le_add
  intro ε he
  apply le_of_tendsto_of_tendsto hlimit tendsto_const_nhds
  filter_upwards [hq.eventually (eventually_gt_atTop (0 : ℕ)),
    hq.eventually (grid_upper hf (div_pos he hc))] with i hi hi'
  refine (compare_grid hc.le hi (hu i) (hsize i) hpos).trans ?_
  refine (mul_le_mul_of_nonneg_left hi' hc.le).trans ?_
  rw [mul_add, mul_div_cancel₀ _ hc.ne']

end FlatEndpoints.Radix
