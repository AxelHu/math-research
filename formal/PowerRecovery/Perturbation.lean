import PowerRecovery.Mixtures

/-! Moving mass without changing the measured responses. -/

noncomputable section
namespace PowerRecovery

open Finset

variable {n : ℕ}

def scale (W : Fin n → ℝ) := 1 / (1+∑ i, W i)

def first (v : ℕ) (m : Fin n → ℕ) (W : Fin n → ℝ) :=
  blend v m (scale W) (fun i => scale W * W i)

def second (v : ℕ) (m : Fin n → ℕ) (W w : Fin n → ℝ) :=
  blend v m (2*scale W) (fun i => scale W * (W i-w i))

theorem scale_pos {W : Fin n → ℝ} (hp : ∀ i, 0 ≤ W i) : 0 < scale W :=
  one_div_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg (fun i _ => hp i)))

theorem first_mix (v : ℕ) (m : Fin n → ℕ) {W : Fin n → ℝ} (hp : ∀ i, 0 ≤ W i) :
    IsMix (first v m W) := by
  have hq := scale_pos hp
  refine ⟨n,v,m,_,_,hq.le,fun i => mul_nonneg hq.le (hp i),?_,rfl⟩
  have e : scale W * (1+∑ i, W i) = 1 := div_mul_cancel₀ _ (one_div_pos.mp hq).ne'
  rw [← mul_sum]
  linarith only [e]

theorem second_mix (v : ℕ) (m : Fin n → ℕ) {W w : Fin n → ℝ}
    (h : ∀ i, |w i| ≤ W i) (hw : ∑ i, w i = 1) : IsMix (second v m W w) := by
  have hq := scale_pos (fun i => (abs_nonneg _).trans (h i))
  have hle (i : Fin n) := sub_nonneg.mpr ((le_abs_self _).trans (h i))
  refine ⟨n,v,m,_,_,mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hq.le,
    fun i => mul_nonneg hq.le (hle i),?_,rfl⟩
  have e : scale W * (1+∑ i, W i) = 1 := div_mul_cancel₀ _ (one_div_pos.mp hq).ne'
  rw [← mul_sum, sum_sub_distrib, hw]
  linarith only [e]

theorem move_moment (v : ℕ) (m : Fin n → ℕ) (W w : Fin n → ℝ) {z : ℝ} (hz : 0 ≤ z) :
    (1+z) * (moment z (second v m W w) - moment z (first v m W)) =
      scale W * (response (param v) z - ∑ i, w i * response (param (m i)) z) := by
  rw [mul_sub, first, second, blend_response _ _ _ _ hz, blend_response _ _ _ _ hz]
  simp only [mul_sub, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  ring

end PowerRecovery
