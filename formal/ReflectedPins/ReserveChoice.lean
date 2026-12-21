import ReflectedPins.PlanRate

/-! All constants precede the choice of length and data. No compactness or diagonal extraction is needed. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

structure Tuning (p : ℕ) (w : ℝ) where
  d : ℝ
  A : Plan 1 1 d (1-d)
  K : ℕ
  t : ℝ
  δ : ℝ
  cutoff : 0 < d
  width : 0 < K
  time : 0 < t
  small : 0 < δ
  control : ∀ {n : ℕ} {E : ℝ}, 1 ≤ E → E ≤ δ*n →
    0 < (n:ℝ) ∧ E ≤ w*n ∧ reserve A n p K E (t*n) d ≤ w*(w*n) ∧
      2*E*n/(t*n) ≤ w*n

theorem tuning (p : ℕ) {w : ℝ} (hw : 0 < w) : Nonempty (Tuning p w) := by
  obtain ⟨d,A,K,t,hd,hK,ht,hR⟩ := low_rate p (show 0 < w^2/2 by positivity)
  let F := reserveFactor A p K d t
  have hF : 0 < F := factor_positive A hd ht p K
  let δ := min w (min (w^2/2/F) (w*t/2))
  have hδ : 0 < δ := lt_min hw (lt_min (by positivity) (by positivity))
  refine ⟨⟨d,A,K,t,δ,hd,hK,ht,hδ,?_⟩⟩
  intro n E hE he
  have hn := pos_of_mul_pos_right (zero_lt_one.trans_le (hE.trans he)) hδ.le
  have h₁ : δ ≤ w := min_le_left _ _
  have h₂ : δ ≤ w^2/2/F := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : δ ≤ w*t/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hn,he.trans (mul_le_mul_of_nonneg_right h₁ hn.le),?_,?_⟩
  · apply (reserve_affine A hd hE hn p K t).trans
    change reserveRate A p K d t*n+F*E ≤ _
    linarith only [mul_le_mul_of_nonneg_right hR hn.le,
      mul_le_mul_of_nonneg_right ((le_div_iff₀ hF).mp h₂) hn.le,
      mul_le_mul_of_nonneg_left he hF.le]
  · rw [relative_bill hn,div_mul_eq_mul_div]
    apply (div_le_iff₀ ht).mpr
    linarith only [he,mul_le_mul_of_nonneg_right h₃ hn.le]

end Shear

end ReflectedPins
