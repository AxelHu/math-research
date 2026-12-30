module

public import FourAnalysis.Polar

@[expose] public section

/-!
# Two-test bound from mixed polarization

Only one Cauchy--Schwarz step is needed. Off the radical the derivative
average vanishes by translating along the other readout.
-/

namespace FourAnalysis

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W]
  {R S : X →+ W} {q : X → ℂ}

lemma mixed_translate (h : Coordinates R S) (hq : Quadratic q) (k t : W) (x : X) :
    diff (h.symm.lift k) q (x + h.lift t) =
      mixed h q k t * diff (h.symm.lift k) q x := by
  rw [mixed, ← second_constant hq _ _ x, recover_diff (unit_diff hq.1 _)]

variable [Fintype X] [Fintype W]

omit [Fintype W] in
lemma cross_vanish (h : Coordinates R S) (hq : Quadratic q) (s : W → ℂ)
    {k : W} (hk : ¬ InRadical h q k) :
    (𝔼 x, diff (h.symm.lift k) (fun y => q y * s (S y)) x) = 0 := by
  obtain ⟨t, ht⟩ := not_forall.mp hk
  let g := diff (h.symm.lift k) (fun y => q y * s (S y))
  have he (x : X) : g (x + h.lift t) = mixed h q k t * g x := by
    unfold g
    rw [diff_mul]
    dsimp only
    rw [mixed_translate h hq, mul_assoc]
    congr 1
    simp only [diff, map_add, h.second_lift, add_zero]
  have hs : mixed h q k t * (𝔼 x, g x) = 1 * (𝔼 x, g x) := by
    rw [one_mul, mul_expect, ← mean_shift g (h.lift t)]
    exact expect_congr rfl (fun x _ => (he x).symm)
  by_contra hz
  exact ht (mul_right_cancel₀ hz hs)

/-- Cross bound in density form. -/
theorem two_bound (h : Coordinates R S) (hq : Quadratic q)
    {r s : W → ℂ} (hr : Bounded r) (hs : Bounded s) :
    ‖𝔼 x, r (R x) * (q x * s (S x))‖ ^ 2 ≤
      (radicalSize h q : ℝ) / Fintype.card W := by
  classical
  have hi (x : X) (k : W) : (r ∘ R) (x + h.symm.lift k) = (r ∘ R) x := by
    simp only [Function.comp_apply, map_add, h.symm.second_lift, add_zero]
  refine (shift_bound h.symm.lift (hr.comp R) hi (fun y => q y * s (S y))).trans ?_
  rw [mean_re]
  calc
    _ ≤ 𝔼 k, if InRadical h q k then (1 : ℝ) else 0 := by
      refine expect_le_expect (fun k _ => ?_)
      by_cases hk : InRadical h q k
      · rw [ite_eq_left hk]
        exact (Complex.re_le_norm _).trans
          (((hq.bounded.mul (hs.comp S)).diff (h.symm.lift k)).mean)
      · rw [ite_eq_right hk, cross_vanish h hq s hk, Complex.zero_re]
    _ = _ := by
      simp only [Fintype.expect_eq_sum_div_card, radicalSize, card_filter, Nat.cast_sum,
        Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Integral rank threshold, requiring no choice of logarithm. -/
def RankAtLeast (h : Coordinates R S) (q : X → ℂ) (ρ : ℕ) : Prop :=
  radicalSize h q * 2 ^ ρ ≤ Fintype.card W

theorem two_rank_bound (h : Coordinates R S) (hq : Quadratic q)
    {r s : W → ℂ} (hr : Bounded r) (hs : Bounded s)
    {ρ : ℕ} (hρ : RankAtLeast h q ρ) :
    ‖𝔼 x, r (R x) * (q x * s (S x))‖ ^ 2 * (2 : ℝ) ^ ρ ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (two_bound h hq hr hs) (by positivity :
    (0 : ℝ) ≤ 2 ^ ρ)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), one_mul]
  unfold RankAtLeast at hρ
  exact_mod_cast hρ

end
end FourAnalysis
