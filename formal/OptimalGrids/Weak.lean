import OptimalGrids.Splitting

/-!
A finite weak (1,1) estimate. The domain and range may differ, so
the output can be restricted to any finite time window. The kernel
bounds and the disjoint rectangles are stated separately.
-/

noncomputable section

namespace OptimalGrids

open Finset

variable {Ω Ξ ι : Type*} [DecidableEq Ω] [Fintype Ω]

def act (K : Ξ → Ω → ℝ) (f : Ω → ℝ) (x : Ξ) := ∑ y, K x y * f y

theorem cancel_kernel (K : Ξ → Ω → ℝ) (f : Ω → ℝ)
    (x : Ξ) (S : Finset Ω) (r : Ω) :
    act K (oscillation S f) x =
      ∑ y ∈ S, (K x y-K x r)*(f y - rowMean S f) := by
  have h : act K (oscillation S f) x = ∑ y ∈ S, K x y * (f y - rowMean S f) := by
    simp only [act, oscillation, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter,
      univ_inter]
  rw [h]
  simp only [sub_mul]
  rw [sum_sub_distrib, ← mul_sum, zero_oscillation, mul_zero, sub_zero]

theorem off_rectangle (K : Ξ → Ω → ℝ) (f : Ω → ℝ)
    (S : Finset Ω) (r : Ω) (outside : Finset Ξ) {H : ℝ} (hH : 0 ≤ H)
    (hker : ∀ y ∈ S, ∑ x ∈ outside, |K x y - K x r| ≤ H) :
    weight outside (act K (oscillation S f)) ≤ H * (2 * weight S f) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (oscillation_cost S f) hH)
  have h₁ := sum_le_sum (s := outside) fun x _ =>
    abs_sum_le_sum_abs (fun y => (K x y - K x r)*(f y - rowMean S f)) S
  simp_rw [weight, cancel_kernel K f _ S r]
  refine h₁.trans ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun y hy => ?_
  simp only [abs_mul, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (hker y hy) (abs_nonneg _)

theorem act_split (K : Ξ → Ω → ℝ) (J : Finset ι) (B : ι → Finset Ω)
    (f : Ω → ℝ) (x : Ξ) :
    act K f x = act K (smoothed J B f) x + ∑ i ∈ J, act K (oscillation (B i) f) x := by
  simp only [act, smoothed, mul_sub, sum_sub_distrib, mul_sum]
  rw [sum_comm (s := J), sub_add_cancel]

theorem tail_budget {a b v : ℝ} (hv : 0 < v) (h : v < |a+b|) :
    v ≤ (4/v)*a^2 + 2*|b| := by
  have h₁ := abs_add_le a b
  by_cases h₂ : v ≤ 2*|b|
  · exact h₂.trans (le_add_of_nonneg_left (by positivity))
  have h₃ : v ≤ 2*|a| := by linarith
  have h₄ : v ≤ 4/v*a^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hv]
    nlinarith [sq_abs a]
  exact h₄.trans (le_add_of_nonneg_right (by positivity))

variable [DecidableEq Ξ] [Fintype Ξ]

/-- The spatial kernel bound is the sum of differences outside the
enlarged rectangles. It is enough to specify the point of subtraction
for each rectangle. -/
theorem weak_estimate (K : Ξ → Ω → ℝ) (f : Ω → ℝ)
    (h₂ : ∀ g, l2sq (act K g) ≤ 64*l2sq g)
    {v A H : ℝ} (hv : 0 < v) (hA : 0 ≤ A) (hH : 0 ≤ H)
    (J : Finset ι) (B : ι → Finset Ω) (E : Finset Ξ) (r : ι → Ω)
    (hdis : (J : Set ι).PairwiseDisjoint B)
    (hlow : ∀ i ∈ J, v*(B i).card ≤ weight (B i) f)
    (hhigh : ∀ i ∈ J, weight (B i) f ≤ 8*v*(B i).card)
    (ho : ∀ x ∉ J.biUnion B, |f x| ≤ v)
    (hsize : (E.card:ℝ) ≤ A * ∑ i ∈ J, ((B i).card:ℝ))
    (hker : ∀ i ∈ J, ∀ y ∈ B i, ∑ x ∈ univ \ E, |K x y-K x (r i)| ≤ H) :
    v * ((univ.filter fun x => v < |act K f x|).card : ℝ) ≤
      (A+2048+4*H) * weight univ f := by
  let g := smoothed J B f
  let bad (x : Ξ) := ∑ i ∈ J, act K (oscillation (B i) f) x
  let S := univ.filter fun x => v < |act K f x|
  let outside := (univ : Finset Ξ) \ E
  have htot : ∑ i ∈ J, weight (B i) f ≤ weight univ f := by
    simp only [weight, ← sum_biUnion hdis]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
  have hex : v * (E.card:ℝ) ≤ A * weight univ f := by
    have h := sum_le_sum hlow
    rw [← mul_sum] at h
    refine le_trans (mul_le_mul_of_nonneg_left hsize hv.le) ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.trans htot) hA
  have hb : weight outside bad ≤ H*(2*weight univ f) := by
    have h := sum_le_sum (s := outside) fun x _ =>
      abs_sum_le_sum_abs (fun i => act K (oscillation (B i) f) x) J
    rw [sum_comm (s := outside)] at h
    refine h.trans ?_
    have his := sum_le_sum fun i hi =>
      off_rectangle K f (B i) (r i) outside hH (hker i hi)
    simp only [← mul_sum] at his
    exact his.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htot (by norm_num)) hH)
  have hg : l2sq (act K g) ≤ 64 * (8 * v * weight univ f) :=
    (h₂ g).trans (mul_le_mul_of_nonneg_left
      (smoothed_square hdis hv hhigh ho) (by norm_num))
  have hs : v * ((S \ E).card:ℝ) ≤ (4/v) * l2sq (act K g) + 2 * weight outside bad := by
    have hpt (x : Ξ) (hx : x ∈ S \ E) : v ≤
        (4/v) * (act K g x)^2 + 2*|bad x| := by
      apply tail_budget hv
      have h : v < |act K f x| := (mem_filter.mp (mem_sdiff.mp hx).1).2
      rw [act_split K J B f x] at h
      exact h
    have h := sum_le_sum hpt
    rw [sum_const, nsmul_eq_mul, mul_comm, sum_add_distrib, ← mul_sum, ← mul_sum] at h
    refine h.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
        (by positivity)
    · have hsub : S \ E ⊆ outside := sdiff_subset_sdiff (subset_univ S) (Subset.refl _)
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _) (by norm_num)
  have h₁ : (4/v)*l2sq (act K g) ≤ 2048*weight univ f := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hv]
    linarith
  have hcard : (S.card:ℝ) ≤ ((S \ E).card:ℝ) + E.card := by
    have hsub : S ⊆ S \ E ∪ E := by
      intro x hx
      by_cases he : x ∈ E
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, he⟩)
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  change v * (S.card:ℝ) ≤ _
  linarith [mul_le_mul_of_nonneg_left hcard hv.le]

end OptimalGrids
