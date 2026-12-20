import FiniteHeightDeficit.Intervals

/-! Weighted cell bounds and the finite sum of cubes. -/

noncomputable section
namespace FiniteHeightDeficit
open Finset MeasureTheory intervalIntegral

variable {a b C L : ℝ} {f w : ℝ → ℝ}

theorem weighted_area (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hw : ContinuousOn w (Set.Icc a b)) (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hl : ∀ x ∈ Set.Icc a b, L ≤ w x) :
    L*(∫ x in a..b, f x) ≤ ∫ x in a..b, f x * w x := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab
    ((continuousOn_const.mul hf).intervalIntegrable_of_Icc hab)
    ((hf.mul hw).intervalIntegrable_of_Icc hab)
  intro x hx
  exact (mul_le_mul_of_nonneg_right (hl x hx) (h0 x hx)).trans_eq (mul_comm _ _)

theorem weighted_tangent (hab : a ≤ b) (hf : ContinuousOn f (Set.Icc a b))
    (hw : ContinuousOn w (Set.Icc a b)) (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hl : ∀ x ∈ Set.Icc a b, L ≤ w x) (hl0 : 0 ≤ L)
    (hc : ConvexOn ℝ (Set.Icc a b) (fun x => f x - C/2*x^2)) :
    C*L*(b-a)^3/24 ≤ ∫ x in a..b, f x * w x := by
  rw [show C*L*(b-a)^3/24 = L*(C*(b-a)^3/24) by ring]
  exact (mul_le_mul_of_nonneg_left (tangent_lower hab hf h0 hc) hl0).trans
    (weighted_area hab hf hw h0 hl)

theorem weighted_chord (hab : a < b) (hf : ContinuousOn f (Set.Icc a b))
    (hw : ContinuousOn w (Set.Icc a b)) (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hl : ∀ x ∈ Set.Icc a b, L ≤ w x) (hl0 : 0 ≤ L)
    (hc : ConcaveOn ℝ (Set.Icc a b) (fun x => f x + C/2*x^2)) :
    C*L*(b-a)^3/12 ≤ ∫ x in a..b, f x * w x := by
  have ha := h0 a (Set.left_mem_Icc.mpr hab.le)
  have hb := h0 b (Set.right_mem_Icc.mpr hab.le)
  rw [show C*L*(b-a)^3/12 = L*(C*(b-a)^3/12) by ring]
  exact (mul_le_mul_of_nonneg_left (chord_lower hab hf ha hb hc) hl0).trans
    (weighted_area hab.le hf hw h0 hl)

theorem cubes {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i)^3 ≤ (s.card:ℝ)^2 * ∑ i ∈ s, (f i)^3 := by
  by_cases h : s = ∅
  · simp [h]
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  let t := (∑ i ∈ s, f i) / s.card
  have ht : 0 ≤ t := div_nonneg (sum_nonneg hf) hn.le
  have hh (i : ι) (hi : i ∈ s) : 3*t^2*f i - 2*t^3 ≤ (f i)^3 := by
    have hw := mul_nonneg (sq_nonneg (f i-t)) (add_nonneg (hf i hi)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht))
    linarith only [hw]
  have hs := sum_le_sum hh
  rw [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hs
  have he : ∑ i ∈ s, f i = t * (s.card : ℝ) := (div_mul_cancel₀ _ hn.ne').symm
  rw [he] at hs ⊢
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (s.card:ℝ))]

end FiniteHeightDeficit
