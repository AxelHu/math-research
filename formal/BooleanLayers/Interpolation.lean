import BooleanLayers.Fill

/-! Multiplication by the selected mass removes the reciprocal from the
overlap. Between successive breakpoints the scaled overlap is a strictly
convex quadratic. Interpolation also works when the left endpoint is zero. -/

noncomputable section
namespace BooleanLayers.Table

open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable (T : Table ι) {P A B : ℝ} {i : ι}

def capped (P w : ℝ) := min 1 (P*w)

theorem scaled_min (hp : 0 ≤ P) (w : ℝ) :
    P * min (1/P) w = capped P w := by
  unfold capped
  rcases hp.eq_or_lt with he|he
  · rw [← he]
    norm_num
  · rw [mul_min_of_nonneg _ _ hp,mul_one_div,div_self he.ne']

theorem scaled_score (hl : T.before i ≤ P) (hu : P ≤ T.ending i) :
    P*T.score P =
      (∑ j, (if j < i then T.p j else 0) * capped P (T.w j)) +
        (P-T.before i)*(P*T.w i) := by
  have hp := (T.before_nonneg i).trans hl
  have ht : capped P (T.w i) = P*T.w i :=
    min_eq_right ((mul_le_mul_of_nonneg_right hu (T.positive i).le).trans
      (T.end_strict i).le)
  rw [T.score_formula hl hu,mul_add,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro j _
    rw [mul_left_comm P,scaled_min hp]
  · rw [mul_left_comm P,scaled_min hp,ht]

theorem capped_affine {w : ℝ} (hw : 0 < w) (ha : A < P) (hb : P < B)
    (h : 1/w ≤ A ∨ B ≤ 1/w) :
    (B-P)*capped A w + (P-A)*capped B w = (B-A)*capped P w := by
  unfold capped
  rcases h with h|h
  · have h₁ := (div_le_iff₀ hw).mp h
    have h₂ := (div_le_iff₀ hw).mp (h.trans ha.le)
    have h₃ := (div_le_iff₀ hw).mp (h.trans (ha.trans hb).le)
    rw [min_eq_left h₁,min_eq_left h₂,min_eq_left h₃]
    ring
  · have h₁ := (le_div_iff₀ hw).mp ((ha.trans hb).le.trans h)
    have h₂ := (le_div_iff₀ hw).mp (hb.le.trans h)
    have h₃ := (le_div_iff₀ hw).mp h
    rw [min_eq_right h₁,min_eq_right h₂,min_eq_right h₃]
    ring

theorem strict_interpolation (hl : T.before i ≤ A) (hu : B ≤ T.ending i)
    (ha : A < P) (hb : P < B)
    (h : ∀ j, 1/T.w j ≤ A ∨ B ≤ 1/T.w j) :
    (B-A)*(P*T.score P) <
      (B-P)*(A*T.score A) + (P-A)*(B*T.score B) := by
  rw [T.scaled_score (hl.trans ha.le) (hb.le.trans hu),
    T.scaled_score hl ((ha.trans hb).le.trans hu),
    T.scaled_score (hl.trans (ha.trans hb).le) hu]
  let f := fun (X : ℝ) (j : ι) => (if j < i then T.p j else 0)*capped X (T.w j)
  have e : (B-P)*(∑ j, f A j) + (P-A)*(∑ j, f B j) = (B-A)*(∑ j, f P j) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold f
    rw [mul_left_comm (B-P),mul_left_comm (P-A),← mul_add,
      capped_affine (T.positive j) ha hb (h j),mul_left_comm (B-A)]
  have hs := mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb))
    (mul_pos (sub_pos.mpr (ha.trans hb)) (T.positive i))
  unfold f at e
  linarith only [hs,e]

theorem better_endpoint (hl : T.before i ≤ A) (hu : B ≤ T.ending i)
    (ha : A < P) (hb : P < B)
    (h : ∀ j, 1/T.w j ≤ A ∨ B ≤ 1/T.w j) :
    (0 < A ∧ T.risk A < T.risk P) ∨ T.risk B < T.risk P := by
  have e := T.strict_interpolation hl hu ha hb h
  have h₀ := (T.before_nonneg i).trans hl
  have h₁ := mul_nonneg (sub_nonneg.mpr hb.le) h₀
  have h₂ := mul_nonneg (sub_nonneg.mpr ha.le) (h₀.trans (ha.trans hb).le)
  by_cases hB : T.risk B < T.risk P
  · exact Or.inr hB
  left
  have h₃ : T.score B ≤ T.score P := by unfold risk at hB; linarith
  have h₄ := mul_le_mul_of_nonneg_left h₃ h₂
  have h₅ : (B-P)*A*T.score P < (B-P)*A*T.score A := by linarith only [e,h₄]
  constructor
  · exact lt_of_le_of_ne h₀ (by
      intro hA
      simp only [← hA,mul_zero,zero_mul] at h₅
      exact h₅.false)
  · have h₆ := lt_of_mul_lt_mul_left h₅ h₁
    unfold risk
    linarith only [h₆]

end BooleanLayers.Table
