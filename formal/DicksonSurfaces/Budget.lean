import DicksonSurfaces.Centered

/-! From the two divisor averages and Hodge to strict domination on the nef cone. -/

noncomputable section
namespace DicksonSurfaces
variable {ι : Type*}

theorem variance_cost (s : Finset ι) (w b k e a m : ι → ℝ)
    {V N u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (main : ∀ i ∈ s, 0 ≤ k i) (bad : ∀ i ∈ s, 0 ≤ e i)
    (bound : ∀ i ∈ s, b i ≤ a i*k i + 2*e i)
    (wmain : ∀ i ∈ s, w i*a i ≤ u*m i)
    (wbad : ∀ i ∈ s, e i ≠ 0 → w i ≤ v)
    (average : ∑ i ∈ s, m i*k i ≤ V)
    (count : ∑ i ∈ s, e i ≤ N)
    (cover : N ≤ 4*V) :
    ∑ i ∈ s, w i*b i ≤ (u+8*v)*V := by
  calc
    _ ≤ ∑ i ∈ s, (u*(m i*k i)+2*v*e i) := by
      apply Finset.sum_le_sum
      intro i hi
      have x : w i * e i ≤ v * e i := by
        by_cases h : e i = 0
        · simp [h]
        · exact mul_le_mul_of_nonneg_right (wbad i hi h) (bad i hi)
      have y := mul_le_mul_of_nonneg_right (wmain i hi) (main i hi)
      linarith only [x, y, mul_le_mul_of_nonneg_left (bound i hi) (hw i hi)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left average hu,
        mul_le_mul_of_nonneg_left (count.trans cover) hv]

theorem principal_cost (s : Finset ι) (p y r : ι → ℝ)
    {ℓ : ℝ} (covered : ∀ i ∈ s, r i ≤ 2/5*p i*y i)
    (average : ∑ i ∈ s, p i*y i ≤ ℓ) :
    ∑ i ∈ s, r i ≤ 2/5 * ℓ := by
  have h := Finset.sum_le_sum covered
  simp_rw [mul_assoc] at h
  rw [← Finset.mul_sum] at h
  exact h.trans (mul_le_mul_of_nonneg_left average (by norm_num))

theorem hodge {V V' c x y : ℝ} (volume : 0 < V) (nef : 0 ≤ c)
    (cost : y ≤ 2/5*c) (bound : V' ≤ 17/50*V)
    (index : x^2*V ≤ V'*c^2) :
    c-(x+y) ≥ c/100 := by
  have a : x^2 ≤ 17/50*c^2 := by
    apply le_of_mul_le_mul_right _ volume
    linarith only [index, mul_le_mul_of_nonneg_right bound (sq_nonneg c)]
  by_contra! h
  have b : 59/100*c < x := by linarith
  have d := mul_self_lt_mul_self (by positivity : 0 ≤ 59/100*c) b
  nlinarith only [d, a, sq_nonneg c]

theorem aggregate (s : Finset ι) (C : ι → ι → ℝ) (A δ b k e a m : ι → ℝ)
    {V N u v c x y : ℝ} (volume : 0 < V) (nef : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (small : u+8*v ≤ 17/50)
    (diag : ∀ i ∈ s, -C i i ≤ weight (A i) (δ i)*b i)
    (mix : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 0 ≤ C i j)
    (phase : ∀ i ∈ s, 1 ≤ A i)
    (main : ∀ i ∈ s, 0 ≤ k i) (bad : ∀ i ∈ s, 0 ≤ e i)
    (bound : ∀ i ∈ s, b i ≤ a i*k i + 2*e i)
    (wmain : ∀ i ∈ s, weight (A i) (δ i)*a i ≤ u*m i)
    (wbad : ∀ i ∈ s, e i ≠ 0 → weight (A i) (δ i) ≤ v)
    (average : ∑ i ∈ s, m i*k i ≤ V)
    (count : ∑ i ∈ s, e i ≤ N) (cover : N ≤ 4*V)
    (cost : y ≤ 2/5*c)
    (index : x^2*V ≤ -(∑ i ∈ s, ∑ j ∈ s, C i j)*c^2) :
    c-(x+y) ≥ c/100 := by
  have hw (i) (hi : i ∈ s) : 0 ≤ weight (A i) (δ i) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (phase i hi))) (sq_nonneg _)
  have vcost := variance_cost s _ b k e a m hu hv hw main bad bound wmain wbad
    average count cover
  have total := (center s C A δ b diag mix).trans vcost
  exact hodge volume nef cost (total.trans (mul_le_mul_of_nonneg_right small volume.le)) index

end DicksonSurfaces
