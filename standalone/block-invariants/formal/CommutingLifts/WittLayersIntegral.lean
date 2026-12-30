module
public import CommutingLifts.WittLayersProjection
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Splitting the selected columns over all Witt lengths at once
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittLayers

open Finset
open scoped Classical

namespace Columns

open Module LinearMap

variable {R V U : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup U] [Module R U]

/-- L records the first i rows. The off-diagonal entries below the
diagonal take their values in pV. There is no common freeness assumption. -/
structure Selection (p : R) (T : End R V) where
  rows : ℕ
  height : ℕ
  L : ℕ → Submodule R V
  first : L 0 = ⊥
  last : L rows = ⊤
  kills : ∀ x : V, p ^ height • x = 0
  step : ∀ i < rows, ∀ x ∈ L (i+1), ∃ y ∈ L i, ∃ z : V, (T - 1) x = y + p • z

variable {p : R} {T : End R V} (S : Selection p T)

theorem descend (n : ℕ) (hn : n ≤ S.rows) (x : V) (hx : x ∈ S.L n) :
    ∃ y : V, ((T - 1) ^ n) x = p • y := by
  induction n generalizing x with
  | zero =>
    rw [S.first, Submodule.mem_bot] at hx
    exact ⟨0, by rw [hx, map_zero, smul_zero]⟩
  | succ n ih =>
    obtain ⟨a, ha, z, hz⟩ := S.step n hn x hx
    obtain ⟨b, hb⟩ := ih (by omega) a ha
    exact ⟨b + ((T - 1) ^ n) z, by
      rw [pow_succ, mul_apply_eq_comp, hz, map_add, map_smul, hb, smul_add]⟩

theorem multiple (h : ℕ) (x : V) :
    ∃ y : V, ((T - 1) ^ (S.rows * h)) x = p ^ h • y := by
  induction h generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ h ih =>
    obtain ⟨y, hy⟩ := descend S S.rows le_rfl x (by rw [S.last]; exact Submodule.mem_top)
    obtain ⟨z, hz⟩ := ih y
    refine ⟨z, ?_⟩
    rw [Nat.mul_succ, pow_add, mul_apply_eq_comp, hy, map_smul, hz, smul_smul, pow_succ']

include S in
theorem bijective : Function.Bijective T := by
  have hn : IsNilpotent (T - 1) := by
    refine ⟨S.rows * S.height, LinearMap.ext fun x => ?_⟩
    obtain ⟨y, hy⟩ := multiple S S.height x
    rw [hy, S.kills, LinearMap.zero_apply]
  apply (End.isUnit_iff T).mp
  simpa only [add_sub_cancel] using hn.isUnit_one_add

variable (Z : U →ₗ[R] V)

include S in
theorem onto : Function.Surjective (T.coprod Z) := by
  intro y
  obtain ⟨x, hx⟩ := (bijective S).surjective y
  exact ⟨(x, 0), by simp [hx]⟩

theorem solve_row (sel : Selection p T) (x : V) :
    T ((LinearEquiv.ofBijective T (bijective sel)).symm x) = x :=
  (LinearEquiv.ofBijective T (bijective sel)).apply_symm_apply x

/-- The unselected columns give the actual kernel over R, including extensions. -/
def remaining (sel : Selection p T) : ker (T.coprod Z) ≃ₗ[R] U where
  toFun x := x.val.2
  invFun y := ⟨((LinearEquiv.ofBijective T (bijective sel)).symm (-Z y), y), by
    change T ((LinearEquiv.ofBijective T (bijective sel)).symm (-Z y)) + Z y = 0
    rw [solve_row sel, neg_add_cancel]⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · apply (bijective sel).injective
      rw [solve_row sel]
      have h : T x.val.1 + Z x.val.2 = 0 := x.property
      exact (eq_neg_of_add_eq_zero_left h).symm
    · rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Columns

end WittLayers

end
end CommutingLifts
