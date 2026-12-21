import TrialitySlices.RationalGap
import Mathlib.Analysis.Complex.Basic

/-!
# The three conjugate traces over a rational base field

Use the same integral power-basis coefficients for all three embeddings,
after multiplying the traces by a single fixed denominator. The gap
estimate below uses only the height bound on the three values.
-/

namespace TrialitySlices

/-- The three images of a cubic primitive element, with irrational sum
of the two nonreal images. -/
structure Roots where
  v : ℂ
  l : ℂ
  r : ℂ
  θ : ℝ
  vl : v ≠ l
  vr : v ≠ r
  lr : l ≠ r
  sum : l + r = (θ : ℂ)
  irr : Irrational θ

/-- Evaluation after the denominator has been cleared. -/
noncomputable def val (x : ℂ) (a b c : ℤ) : ℂ :=
  a + x * b + x ^ 2 * c

namespace Roots

variable (P : Roots)

noncomputable def det : ℂ := (P.v - P.l) * (P.v - P.r) * (P.l - P.r)

theorem det_ne : P.det ≠ 0 :=
  mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr P.vl) (sub_ne_zero.mpr P.vr))
    (sub_ne_zero.mpr P.lr)

theorem vandermonde (a b c : ℤ) :
    P.det * (c : ℂ) =
      (P.l - P.r) * val P.v a b c - (P.v - P.r) * val P.l a b c +
      (P.v - P.l) * val P.r a b c := by
  unfold det val
  ring

theorem factor (a b c : ℤ) :
    val P.l a b c - val P.r a b c =
      (P.l - P.r) * (((b : ℝ) + P.θ * c : ℝ) : ℂ) := by
  rw [Complex.ofReal_add, Complex.ofReal_mul, ← P.sum,
    Complex.ofReal_intCast, Complex.ofReal_intCast]
  unfold val
  ring

/-- A constant for bounding the last coefficient from the three values. -/
noncomputable def inverseCost : ℝ :=
  (‖P.l - P.r‖ + ‖P.v - P.r‖ + ‖P.v - P.l‖) / ‖P.det‖

theorem coefficient_le {a b c : ℤ} {M : ℝ}
    (hv : ‖val P.v a b c‖ ≤ M) (hl : ‖val P.l a b c‖ ≤ M)
    (hr : ‖val P.r a b c‖ ≤ M) :
    |(c : ℝ)| ≤ P.inverseCost * M := by
  unfold inverseCost
  rw [div_mul_eq_mul_div₀, le_div_iff₀ (norm_pos_iff.mpr P.det_ne), mul_comm]
  have h : ‖(c : ℂ)‖ = |(c : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  rw [← h, ← norm_mul, P.vandermonde]
  apply (norm_add_le _ _).trans
  rw [add_mul, add_mul]
  refine add_le_add ((norm_sub_le _ _).trans ?_) ?_
  · rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)

theorem gap {t : ℝ} (ht : 0 ≤ t) (hf : RothFinite P.θ t) (C : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (a b c : ℤ) (H : ℝ), 1 ≤ H →
      val P.l a b c ≠ val P.r a b c →
      ‖val P.v a b c‖ ≤ C * H ^ 2 → ‖val P.l a b c‖ ≤ C * H ^ 2 →
      ‖val P.r a b c‖ ≤ C * H ^ 2 →
      κ ≤ ‖val P.l a b c - val P.r a b c‖ * H ^ (2 * t) := by
  obtain ⟨k, hk, h⟩ := linear_form_gap P.irr ht hf
  let W := max 1 (P.inverseCost * C)
  have hW : 1 ≤ W := le_max_left _ _
  have hW' : 0 < W := zero_lt_one.trans_le hW
  have hp := Real.rpow_pos_of_pos hW' t
  have hd := norm_pos_iff.mpr (sub_ne_zero.mpr P.lr)
  refine ⟨‖P.l - P.r‖ * k / W ^ t, div_pos (mul_pos hd hk) hp, ?_⟩
  intro a b c H hH hne hv hl hr
  have hbc : b ≠ 0 ∨ c ≠ 0 := by
    by_contra! hzero
    exact hne (by simp [val, hzero.1, hzero.2])
  have hH2 : 1 ≤ H ^ 2 := one_le_pow₀ hH
  have hb : |(c : ℝ)| ≤ W * H ^ 2 := by
    apply (P.coefficient_le hv hl hr).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  have hlin := h b c _ hbc (one_le_mul_of_one_le_of_one_le hW hH2) hb
  have hpw : H ^ (2 * t) = (H ^ 2) ^ t := by
    simpa using Real.rpow_natCast_mul (zero_le_one.trans hH) 2 t
  rw [Real.mul_rpow hW'.le (sq_nonneg _)] at hlin
  rw [div_le_iff₀ hp, P.factor, norm_mul, Complex.norm_real, Real.norm_eq_abs, hpw]
  apply (mul_le_mul_of_nonneg_left hlin hd.le).trans
  exact le_of_eq (by ring)

end Roots

end TrialitySlices
