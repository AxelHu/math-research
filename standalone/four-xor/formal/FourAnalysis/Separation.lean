module

public import FourAnalysis.Replacement
public import FourAnalysis.Cross
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Four-site correlation bound

The only analytic input is a quantitative U³ inverse theorem on W.
The remaining input is the rank threshold for the actual mixed pairing
after two arbitrary genuine quadratic twists.
-/

namespace FourAnalysis

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W]
  {A B R S : X →+ W} {q : X → ℂ} {a b r s : W → ℂ} {ρ C : ℕ}

/-- Incorporate the two replacement phases into the original phase. -/
def twist (A B : X →+ W) (q : X → ℂ) (p t : W → ℂ) (x : X) : ℂ :=
  q x * (p (A x) * t (B x))

lemma quadratic_twist (A B : X →+ W) (hq : Quadratic q)
    {p t : W → ℂ} (hp : Quadratic p) (ht : Quadratic t) :
    Quadratic (twist A B q p t) := hq.mul ((hp.comp A).mul (ht.comp B))

/-- Exact pairing to be estimated in applications. -/
lemma mixed_twist (h : Coordinates R S) (A B : X →+ W)
    (q : X → ℂ) (p t : W → ℂ) (k l : W) :
    mixed h (twist A B q p t) k l = mixed h q k l *
      (diff (A (h.lift l)) (diff (A (h.symm.lift k)) p) 0 *
       diff (B (h.lift l)) (diff (B (h.symm.lift k)) t) 0) := by
  change mixed h (fun x => q x * ((p ∘ A) x * (t ∘ B) x)) k l = _
  simp only [mixed, diff_mul, diff_comp]
  simp only [Function.comp_apply, map_zero]

variable [Fintype X] [Fintype W]

/-- Four tests reduce to two arbitrary tests against a twisted quadratic kernel. -/
theorem four_to_two (inv : Inverse W C)
    (hAB : Coordinates A B) (hAR : Coordinates A R) (hAS : Coordinates A S)
    (hBR : Coordinates B R) (hBS : Coordinates B S)
    (hq : Quadratic q) (ha : Bounded a) (hb : Bounded b) (hr : Bounded r) (hs : Bounded s) :
    ∃ p t : W → ℂ, Quadratic p ∧ Quadratic t ∧
      bias A B R S q a b r s ^ ((2 * C) ^ 2) ≤
        ‖𝔼 x, r (R x) * (twist A B q p t x * s (S x))‖ := by
  obtain ⟨p, t, hp, ht, he⟩ := replace_two inv hAB hAR hAS hBR hBS hq ha hb hr hs
  refine ⟨p, t, hp, ht, he.trans_eq ?_⟩
  unfold bias
  congr 1
  refine expect_congr rfl (fun x _ => ?_)
  unfold twist
  ring

/-- The exponent cost is exactly two station losses and one square. -/
theorem four_rank_bound (inv : Inverse W C)
    (hAB : Coordinates A B) (hAR : Coordinates A R) (hAS : Coordinates A S)
    (hBR : Coordinates B R) (hBS : Coordinates B S) (hRS : Coordinates R S)
    (hq : Quadratic q)
    (rank : ∀ p t : W → ℂ, Quadratic p → Quadratic t → RankAtLeast hRS (twist A B q p t) ρ)
    (ha : Bounded a) (hb : Bounded b) (hr : Bounded r) (hs : Bounded s) :
    bias A B R S q a b r s ^ (8 * C ^ 2) * (2 : ℝ) ^ ρ ≤ 1 := by
  obtain ⟨p, t, hp, ht, he⟩ := four_to_two inv hAB hAR hAS hBR hBS hq ha hb hr hs
  rw [show 8 * C ^ 2 = (2 * C) ^ 2 * 2 by ring, pow_mul]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by unfold bias; positivity) he 2) (by positivity : (0 : ℝ) ≤ 2 ^ ρ)).trans ?_
  exact two_rank_bound hRS (quadratic_twist A B hq hp ht) hr hs (rank p t hp ht)

lemma power_decay {b : ℝ} {n ρ : ℕ} (hn : 0 < n) (hb : b ^ n * (2 : ℝ) ^ ρ ≤ 1) :
    b ≤ (2 : ℝ) ^ (-(ρ : ℝ) / n) := by
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ _
    (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast, ← one_div, le_div_iff₀ (by positivity)]
  exact hb

/-- Exponential decay with a constant independent of the group size. -/
theorem four_decay (inv : Inverse W C) (hC : 0 < C)
    (hAB : Coordinates A B) (hAR : Coordinates A R) (hAS : Coordinates A S)
    (hBR : Coordinates B R) (hBS : Coordinates B S) (hRS : Coordinates R S)
    (hq : Quadratic q)
    (rank : ∀ p t : W → ℂ, Quadratic p → Quadratic t → RankAtLeast hRS (twist A B q p t) ρ)
    (ha : Bounded a) (hb : Bounded b) (hr : Bounded r) (hs : Bounded s) :
    bias A B R S q a b r s ≤ (2 : ℝ) ^ (-(ρ : ℝ) / (8 * (C : ℝ) ^ 2)) := by
  have he := four_rank_bound inv hAB hAR hAS hBR hBS hRS hq rank ha hb hr hs
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
    power_decay (by positivity : 0 < 8 * C ^ 2) he

end
end FourAnalysis
