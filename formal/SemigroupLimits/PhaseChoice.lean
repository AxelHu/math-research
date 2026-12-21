import SemigroupLimits.GapDensity
import Mathlib.Tactic.FieldSimp

/-!
# Two phases and two signs

Both choices are essential. The polynomial and the prescribed target
may be arbitrary complex numbers. There is no reality or positivity
restriction on the coefficients of the test polynomial.
-/

namespace SemigroupLimits

noncomputable section

theorem opposite_signs (a b : ℂ) : ‖b‖ ≤ ‖a+b‖ ∨ ‖b‖ ≤ ‖a-b‖ := by
  have h := norm_sub_le (a+b) (a-b)
  rw [show a+b-(a-b) = 2*b by ring, norm_mul, Complex.norm_two] at h
  by_contra! h'
  linarith [h'.1, h'.2]

theorem choose_phase (P F : Wave) :
    ∃ c : ℂ, ‖c‖ = 1 ∧
      ‖avg (P * star F)‖ ≤ ‖avg (P * (c • F + star (c • F)))‖ := by
  rcases opposite_signs (avg (P*F)) (avg (P*star F)) with h | h
  · exact ⟨1, norm_one, by simpa [mul_add] using h⟩
  · refine ⟨Complex.I, Complex.norm_I, ?_⟩
    rw [star_smul, Complex.star_def, Complex.conj_I, mul_add,
      mul_smul_comm, mul_smul_comm, avg_add, avg_smul, avg_smul,
      neg_mul, ← sub_eq_add_neg, ← mul_sub, norm_mul, Complex.norm_I, one_mul]
    exact h

theorem choose_sign (P G : Wave) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 4 * |c| * R ≤ 1 ∧
      ‖avg (P * (G + star G))‖ ≤ 4 * R * ‖avg (P * perturb G c) - z‖ := by
  let r := (4*R)⁻¹
  have hr : 0 < r := by dsimp [r]; positivity
  have hir : 4 * r * R = 1 := by dsimp [r]; field_simp
  let a := avg P - z
  let b := avg (P * (G + star G))
  have hb : ‖(r:ℂ) * b‖ = r * ‖b‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hr.le]
  have hh : ∀ x : ℝ, r * ‖b‖ ≤ x → ‖b‖ ≤ 4 * R * x := by
    intro x hx
    rw [mul_comm r, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm x] at hx
    exact hx
  rcases opposite_signs a ((r:ℂ)*b) with h | h <;> rw [hb] at h
  · refine ⟨r, by rw [abs_of_pos hr, hir], hh _ ?_⟩
    rw [perturb, mul_add, mul_one, mul_smul_comm, avg_add, avg_smul]
    rw [show avg P + (r:ℂ)*b - z = a + (r:ℂ)*b by dsimp [a]; ring]
    exact h
  · refine ⟨-r, by rw [abs_neg, abs_of_pos hr, hir], hh _ ?_⟩
    rw [perturb, mul_add, mul_one, mul_smul_comm, avg_add, avg_smul, Complex.ofReal_neg]
    rw [show avg P + -(r:ℂ)*b - z = a - (r:ℂ)*b by dsimp [a]; ring]
    exact h

theorem Above.detect {B : ℤ} {F : Wave} (hB : 0 ≤ B) (hF : Above B F)
    (hA : AnalyticWave F) {R : ℝ} (hR : 0 < R) (hm : ∀ x, ‖F x‖ ≤ R)
    (P : Wave) (z : ℂ) :
    ∃ f, GapDensity B f ∧ ‖avg (P * star F)‖ ≤ 4 * R * ‖avg (P*f) - z‖ := by
  obtain ⟨a, ha, h₁⟩ := choose_phase P F
  obtain ⟨c, hc, h₂⟩ := choose_sign P (a • F) z hR
  have h : ∀ x, ‖(a • F) x‖ ≤ R := by
    intro x
    rw [ContinuousMap.smul_apply, norm_smul, ha, one_mul]
    exact hm x
  exact ⟨_, (hF.smul a).perturb hB (hA.smul _) h hc, h₁.trans h₂⟩

end
end SemigroupLimits
