import ThreeIndicators.Majorant

/-! A rational lower bound for each norm, with a cubic error in the root gap. -/

noncomputable section
namespace ThreeIndicators

variable {x y z n k s m : ℝ}

theorem approx_bounds (hk : 0 < k) (hs : 0 < s) (hm : 0 < m) (hk₂ : k^2 = n)
    (hm₂ : s^2 ≤ n*m) :
    s/k ≤ approx n k s m ∧ approx n k s m ≤ Real.sqrt m := by
  subst n
  have hd : 0 < k^2*m + 3*s^2 := by positivity
  have hkL : s ≤ k * Real.sqrt m := by
    rw [← sq_le_sq₀ hs.le (by positivity),mul_pow,Real.sq_sqrt hm.le]
    exact hm₂
  unfold approx
  constructor
  · field_simp
    linarith only [hm₂]
  · rw [div_le_iff₀ (by positivity)]
    have he : Real.sqrt m * (k * (k^2*m+3*s^2)) - s*(3*k^2*m+s^2) =
        (k*Real.sqrt m - s)^3 := by
      have he := Real.sq_sqrt hm.le
      linear_combination (3*s*k^2 - k^3*Real.sqrt m) * he
    rw [← sub_nonneg,he]
    exact pow_nonneg (sub_nonneg.mpr hkL) _

theorem pair_bounds (hx : 0 < x) (hy : 0 < y) :
    2*(x+y) ≤ 3*pairApprox x y ∧ pairApprox x y ≤ Real.sqrt (x^2+y^2) := by
  have h := approx_bounds (n := 2) (k := Real.sqrt 2) (s := x+y) (m := x^2+y^2)
    (by positivity) (by positivity) (by positivity) (Real.sq_sqrt (by norm_num))
    (by nlinarith [sq_nonneg (x-y)])
  refine ⟨?_,h.2⟩
  have hr : 2*Real.sqrt 2 ≤ 3 := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  apply le_trans _ (mul_le_mul_of_nonneg_left h.1 (by norm_num : (0:ℝ) ≤ 3))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hr (add_pos hx hy).le]

theorem triple_bounds (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < tripleApprox x y z ∧ tripleApprox x y z ≤ Real.sqrt (x^2+y^2+z^2) := by
  have h := approx_bounds (n := 3) (k := Real.sqrt 3) (s := x+y+z) (m := x^2+y^2+z^2)
    (by positivity) (by positivity) (by positivity) (Real.sq_sqrt (by norm_num))
    (by nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)])
  exact ⟨lt_of_lt_of_le (by positivity) h.1,h.2⟩

theorem norm_le_sum (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    Real.sqrt (x^2+y^2+z^2) ≤ x+y+z := by
  rw [← sq_le_sq₀ (by positivity) (by positivity),Real.sq_sqrt (by positivity)]
  nlinarith

end ThreeIndicators
