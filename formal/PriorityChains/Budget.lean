import PriorityChains.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A dual quadratic inequality at each step, followed by induction on the labels. -/

noncomputable section
namespace PriorityChains
open Finset MeasureTheory ThreeIndicators.Priority

theorem one_label {h p : ℝ} (hh : 0 < h) (hp : 0 < p) (m f L C D s : ℝ)
    (hb : 2*(s*p/h)*L ≤ C + (s*p/h)^2*(D-h*m^2)) :
    2*s*(h*(f*m+L)) ≤ (h*f^2+h^2*C)/p + s^2*p*D := by
  have ha : 2*s*p*h*L ≤ h^2*C + (s*p)^2*(D-h*m^2) := by
    field_simp at hb
    linarith only [hb]
  field_simp
  linarith only [ha,mul_nonneg hh.le (sq_nonneg (f-s*p*m))]

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {T : ι → Set Ω} {h w : ι → ℝ} {D : ℝ}

theorem recursive_budget (hh : ∀ i, 0 < h i) (hw : ∀ i, 0 < w i)
    (hT : ∀ i, MeasurableSet (T i)) (S : Finset ι) (hd : charges μ T h S D)
    (f : ℝ → ℝ) (s : ℝ) :
    2*s*mass μ T h S f ≤ bound h w S.card S f + s^2*D := by
  induction S using Finset.strongInductionOn generalizing D f s with
  | _ S ih =>
    by_cases he : S = ∅
    · subst S
      simp only [mass_empty,mul_zero,card_empty,bound,zero_add]
      exact mul_nonneg (sq_nonneg _) hd.nonnegative
    have hs := nonempty_iff_ne_empty.mpr he
    have hW : 0 < total w S := sum_pos (fun i _ => hw i) hs
    have hp : ∑ i ∈ S, (w i / total w S) = 1 := by
      rw [← sum_div]
      exact div_self hW.ne'
    have hwD : s^2*D = ∑ i ∈ S, s^2*(w i / total w S)*D := by
      rw [← sum_mul,← mul_sum,hp,mul_one]
    have hc : S.card = S.card-1+1 := by
      have := card_pos.mpr hs
      omega
    rw [mass_split μ hT,mul_sum,hwD,hc,bound,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have hi' := ih (S.erase i) (erase_ssubset hi) (hd.after hT hi)
      (step f (total h S)) (s*(w i / total w S)/h i)
    rw [card_erase_of_mem hi] at hi'
    exact one_label (hh i) (div_pos (hw i) hW) _ _ _ _ _ _ hi'

end PriorityChains
