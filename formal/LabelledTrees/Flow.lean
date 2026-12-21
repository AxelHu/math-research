import LabelledTrees.Generating

/-!
# Bounds on one binomial step and the iterates of a fractional map
-/

namespace LabelledTrees

theorem step_upper {M : ℕ} (hM : 2 ≤ M) {x : ℝ} (hx : 0 ≤ x)
    (h : varianceHalf M * x < 1) : binomialStep M x ≤ flow (varianceHalf M) x := by
  have hsub : ∀ t ∈ Set.Icc 0 x, varianceHalf M * t < 1 := fun t ht ↦
    (mul_le_mul_of_nonneg_left ht.2 (varianceHalf_pos hM).le).trans_lt h
  exact compare_at hx (fun t _ ↦ binomial_deriv hM t) (g' := slope (varianceHalf M))
    (fun t ht ↦ flow_deriv (hsub t ht))
    (fun t ht ↦ slope_upper hM ht.1 (hsub t ht))
    (by simp [binomialStep, flow])

theorem step_lower {M : ℕ} (hM : 2 ≤ M) {x L : ℝ} (hx : 0 ≤ x)
    (h : varianceHalf M * x < 1) (hL : x ≤ L) :
    flow (lowerRate (varianceHalf M) L) x ≤ binomialStep M x := by
  let b := lowerRate (varianceHalf M) L
  have hb : b ≤ varianceHalf M := (lowerRate_bounds (varianceHalf_pos hM) (hx.trans hL)).2
  have hsub : ∀ t ∈ Set.Icc 0 x, b * t < 1 := fun t ht ↦
    (mul_le_mul hb ht.2 ht.1 (varianceHalf_pos hM).le).trans_lt h
  exact compare_at hx (f' := slope b) (fun t ht ↦ flow_deriv (hsub t ht))
    (fun t _ ↦ binomial_deriv hM t) (fun _ ht ↦ slope_lower hM ht.1 (ht.2.trans hL))
    (by simp [binomialStep, flow])

theorem flow_mono {a b x y : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : b * y < 1) :
    flow a x ≤ flow b y ∧ slope a x ≤ slope b y := by
  have hd := sub_le_sub_left (mul_le_mul hab hxy hx (ha.trans hab)) 1
  have hp := sub_pos.mpr hy
  exact ⟨(div_le_div_of_nonneg_left hx hp hd).trans (div_le_div_of_nonneg_right hxy hp.le),
    div_le_div_of_nonneg_left zero_le_one (pow_pos hp 2) (pow_le_pow_left₀ hp.le hd 2)⟩

theorem flow_formula {a u : ℝ} {n : ℕ} (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hn : (n + 1 : ℝ) * a * u < 1) :
    a * flow (n * a) u < 1 ∧
    flow a (flow (n * a) u) = flow ((n + 1) * a) u ∧
    slope a (flow (n * a) u) * slope (n * a) u = slope ((n + 1) * a) u := by
  have h₀ : 0 < 1 - n * a * u := by nlinarith [mul_nonneg ha hu]
  have h₁ : 0 < 1 - (n + 1 : ℝ) * a * u := sub_pos.mpr hn
  have ht : 1 - a * flow (n * a) u =
      (1 - (n + 1 : ℝ) * a * u) / (1 - n * a * u) := by
    unfold flow
    rw [← mul_div_assoc]
    apply (eq_div_iff h₀.ne').mpr
    rw [sub_mul, div_mul_cancel₀ _ h₀.ne']
    ring
  refine ⟨sub_pos.mp (ht.symm ▸ div_pos h₁ h₀), ?_, ?_⟩
  · change flow (n * a) u / (1 - a * flow (n * a) u) = _
    rw [ht]
    unfold flow
    rw [div_div_div_cancel_right₀ h₀.ne']
  · unfold slope
    rw [ht]
    field_simp

end LabelledTrees
