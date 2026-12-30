module

public import FourAnalysis.Quadratic

@[expose] public section

/-!
# Three directional Cauchy--Schwarz steps

To control one test, each of the other three readouts need only form
coordinates with that particular test. The three lifts may differ.
-/

namespace FourAnalysis

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W] [Fintype X] [Fintype W]
  {A B R S : X →+ W}

private lemma lift_two {z : ℂ} {f g : W → ℂ}
    (h : ‖z‖ ^ 2 ≤ (𝔼 a, f a).re) (h' : ∀ a, ‖f a‖ ^ 2 ≤ (g a).re) :
    ‖z‖ ^ 4 ≤ (𝔼 a, g a).re := by
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ((re_mean_sq f).trans ?_)
  rw [mean_re]
  exact expect_le_expect (fun i _ => h' i)

private lemma lift_four {z : ℂ} {f g : W → ℂ}
    (h : ‖z‖ ^ 2 ≤ (𝔼 a, f a).re) (h' : ∀ a, ‖f a‖ ^ 4 ≤ (g a).re) :
    ‖z‖ ^ 8 ≤ (𝔼 a, g a).re := by
  have h₄ : ‖z‖ ^ 4 ≤ 𝔼 a, ‖f a‖ ^ 2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans (re_mean_sq f)
  have hj : (𝔼 a, ‖f a‖ ^ 2) ^ 2 ≤ 𝔼 a, (‖f a‖ ^ 2) ^ 2 := by
    simpa using expect_mul_sq_le_sq_mul_sq univ (fun a => ‖f a‖ ^ 2) (fun _ => (1 : ℝ))
  rw [show 8 = 4 * 2 by rfl, pow_mul, mean_re]
  refine (pow_le_pow_left₀ (by positivity) h₄ 2).trans (hj.trans ?_)
  refine expect_le_expect (fun a _ => ?_)
  rw [← pow_mul]
  exact h' a

private lemma strip (h : Coordinates A B) {b : W → ℂ} (hb : Bounded b) (v : X → ℂ) :
    ‖𝔼 x, b (B x) * v x‖ ^ 2 ≤ (𝔼 t, 𝔼 x, diff (h.lift t) v x).re := by
  apply shift_bound h.lift (hb.comp B)
  intro x t
  simp only [Function.comp_apply, map_add, h.second_lift, add_zero]

private lemma strip_two (hR : Coordinates A R) (hS : Coordinates A S)
    {r s : W → ℂ} (hr : Bounded r) (hs : Bounded s) (v : X → ℂ) :
    ‖𝔼 x, r (R x) * (s (S x) * v x)‖ ^ 4 ≤
      (𝔼 b, 𝔼 c, 𝔼 x, diff (hS.lift c) (diff (hR.lift b) v) x).re := by
  refine lift_two (strip hR hr (fun x => s (S x) * v x)) ?_
  intro b
  change ‖𝔼 x, diff (hR.lift b) (fun y => (s ∘ S) y * v y) x‖ ^ 2 ≤ _
  simp only [diff_mul, diff_comp]
  exact strip hS (hs.diff (S (hR.lift b))) _

lemma strip_three (hB : Coordinates A B) (hR : Coordinates A R) (hS : Coordinates A S)
    {b r s : W → ℂ} (hb : Bounded b) (hr : Bounded r) (hs : Bounded s) (v : X → ℂ) :
    ‖𝔼 x, b (B x) * (r (R x) * (s (S x) * v x))‖ ^ 8 ≤
      (𝔼 i, 𝔼 j, 𝔼 k, 𝔼 x, diff (hS.lift k) (diff (hR.lift j) (diff (hB.lift i) v)) x).re := by
  refine lift_four (strip hB hb (fun x => r (R x) * (s (S x) * v x))) ?_
  intro i
  change ‖𝔼 x, diff (hB.lift i) (fun y => (r ∘ R) y * ((s ∘ S) y * v y)) x‖ ^ 4 ≤ _
  simp only [diff_mul, diff_comp]
  exact strip_two hR hS (hr.diff (R (hB.lift i))) (hs.diff (S (hB.lift i))) _

/-- A weighted generalized von Neumann inequality. -/
theorem controlled (hB : Coordinates A B) (hR : Coordinates A R) (hS : Coordinates A S)
    {q : X → ℂ} (hq : Quadratic q) {b r s : W → ℂ}
    (hb : Bounded b) (hr : Bounded r) (hs : Bounded s) (a : W → ℂ) :
    ‖𝔼 x, a (A x) * (q x * (b (B x) * (r (R x) * s (S x))))‖ ^ 8 ≤ U3Power a := by
  have hn := strip_three hB hR hS hb hr hs (fun x => (a ∘ A) x * q x)
  have he : (𝔼 x, a (A x) * (q x * (b (B x) * (r (R x) * s (S x))))) =
      𝔼 x, b (B x) * (r (R x) * (s (S x) * ((a ∘ A) x * q x))) := by
    refine expect_congr rfl (fun x _ => ?_)
    simp only [Function.comp_apply]
    ring
  rw [he]
  refine hn.trans_eq ?_
  simp only [diff_mul, diff_comp, hB.first_lift, hR.first_lift, hS.first_lift,
    hq.2, mul_one]
  simp only [Function.comp_apply]
  simp_rw [hB.uniform]
  rfl

end
end FourAnalysis
