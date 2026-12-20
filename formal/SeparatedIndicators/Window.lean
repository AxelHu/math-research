import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
The singleton test dominates every gapped pattern in the geometric
critical window. The probability estimate is written with an arbitrary
finite law on configurations. It does not assume independence.
-/

noncomputable section
namespace SeparatedIndicators.Window
open Finset

theorem conditional_fifth {p r : ℝ} (hp : p ≤ 1/6) (hr : r ≤ 1/6) :
    p/(1-r) ≤ 1/5 := by
  rw [div_le_iff₀ (by linarith : 0 < 1-r)]
  linarith only [hp,hr]

theorem affine_lower {B s a b θ Θ : ℝ} (ha : s ≤ B) (hb : s ≤ B-Θ*(a-b))
    (hθ : 0 ≤ θ) (ht : θ ≤ Θ) : s ≤ B-θ*(a-b) := by
  rcases le_total a b with h|h
  · linarith only [ha,mul_nonpos_of_nonneg_of_nonpos hθ (sub_nonpos.mpr h)]
  · exact hb.trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h)) B)

theorem sqrt_step {z : ℝ} (hz : 0 ≤ z) : Real.sqrt (1+z) ≤ 1+z/2 := by
  have hu : 0 ≤ 1+z := by positivity
  have hp : 0 ≤ Real.sqrt (1+z) := Real.sqrt_nonneg _
  nlinarith only [Real.sq_sqrt hu,sq_nonneg z,hz,hp]

/-- Here b is the later tail factor, x the ratio of its scale to the
first, and s the right side required by the actual pattern. -/
theorem gap_pattern {B b x V w θ Θ Z s : ℝ}
    (hx : 0 ≤ x) (hθ : 0 ≤ θ) (ht : θ ≤ Θ)
    (hfull : s ≤ B) (hgap : s ≤ Real.sqrt (1+x^2*b^2))
    (hs : 1 ≤ B-Θ*(w*Z)) (hm : x*b^2/2 ≤ 4/5*Θ*V) :
    s ≤ B-θ*(w*Z-4/5*x*V) := by
  refine affine_lower hfull ?_ hθ ht
  have hh := hgap.trans (sqrt_step (show 0 ≤ x^2*b^2 by positivity))
  linarith only [hh,hs,mul_le_mul_of_nonneg_left hm hx]

variable {α : Type*} [Fintype α]

theorem support_average (π : α → ℝ) (out later : α → Prop)
    [DecidablePred out] [DecidablePred later] {g f : α → ℝ}
    {B θ z X : ℝ} (hπ : ∀ a, 0 ≤ π a) (hx : 0 ≤ X)
    (hb : ∑ a, π a*f a = B)
    (ht : ∑ a, (if out a then π a else 0) = θ)
    (hj : ∑ a, (if out a ∧ later a then π a else 0) ≤ θ/5)
    (hn : ∀ a, ¬out a → f a ≤ g a)
    (hs : ∀ a, out a → f a-z ≤ g a)
    (hgood : ∀ a, out a → ¬later a → f a-z+X ≤ g a) :
    B-θ*(z-4/5*X) ≤ ∑ a, π a*g a := by
  have h : ∑ a, (π a*f a - (if out a then π a else 0)*(z-X) -
        (if out a ∧ later a then π a else 0)*X) ≤ ∑ a, π a*g a := by
    apply sum_le_sum
    intro a _
    by_cases ho : out a
    · by_cases hl : later a
      · simp only [if_pos ho,if_pos (And.intro ho hl)]
        linarith only [mul_le_mul_of_nonneg_left (hs a ho) (hπ a)]
      · simp only [if_pos ho,if_neg (show ¬(out a ∧ later a) from fun h => hl h.2)]
        linarith only [mul_le_mul_of_nonneg_left (hgood a ho hl) (hπ a)]
    · simp only [if_neg ho,if_neg (show ¬(out a ∧ later a) from fun h => ho h.1)]
      linarith only [mul_le_mul_of_nonneg_left (hn a ho) (hπ a)]
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,hb,ht] at h
  linarith only [h,mul_le_mul_of_nonneg_right hj hx]

end SeparatedIndicators.Window
