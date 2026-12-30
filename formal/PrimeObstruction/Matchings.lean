import PrimeObstruction.Diagonals
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Restrictions to permutation graphs

A pair of coordinates can be moved to any prescribed distinct pair in
the same fibres. The six matchings on a triple then give a triangle
identity without averaging by six.
-/

noncomputable section
namespace PrimeObstruction

variable {σ α : Type*} [DecidableEq σ]

private theorem swap_fibre {v : σ → α} {i u : σ} (hi : v i = v u) (z : σ) :
    v (Equiv.swap i u z) = v z := by
  by_cases hiz : z = i
  · subst z
    rw [Equiv.swap_apply_left, hi]
  by_cases huz : z = u
  · subst z
    rw [Equiv.swap_apply_right, hi]
  rw [Equiv.swap_apply_of_ne_of_ne hiz huz]

theorem pair_permutation {v : σ → α} {i j u w : σ}
    (hij : i ≠ j) (huw : u ≠ w) (hi : v i = v u) (hj : v j = v w) :
    ∃ π : Equiv.Perm σ, π i = u ∧ π j = w ∧ ∀ z, v (π z) = v z := by
  let τ := Equiv.swap i u
  have hτ : τ i = u := Equiv.swap_apply_left _ _
  have hne : u ≠ τ j := by
    rw [← hτ]
    exact τ.injective.ne hij
  have hw : v (τ j) = v w := (swap_fibre hi _).trans hj
  refine ⟨τ.trans (Equiv.swap (τ j) w), ?_, ?_, ?_⟩
  · rw [Equiv.trans_apply, hτ, Equiv.swap_apply_of_ne_of_ne hne huw]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  · intro z
    exact (swap_fibre hw _).trans (swap_fibre hi z)

variable {R : Type*} [CommRing R]
open MvPolynomial

/-- Blocks of the exterior derivative and coefficients of the one-form. -/
structure MatchingData (σ R : Type*) [CommRing R] where
  A : σ → σ → MvPolynomial σ R
  D : σ → σ → MvPolynomial σ R
  T : σ → σ → MvPolynomial σ R
  E : σ → MvPolynomial σ R
  O : σ → MvPolynomial σ R
  diagonal : ∀ i, D i i = 0
  skew : ∀ i j, D j i = - D i j
  graph : ∀ (r : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (π : Equiv.Perm σ),
    (∀ z, r (X (π z)) = r (X z)) →
    (∀ i, r (E i + O (π i)) = 0) ∧
    ∀ i j, r (A i j + T i (π j) - T j (π i) + D (π i) (π j)) = 0

namespace MatchingData
variable (M : MatchingData σ R)

def B (h i : σ) := M.T h i + M.D h i

theorem paired (r : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    {i j u w : σ} (hij : i ≠ j) (huw : u ≠ w)
    (hi : r (X i) = r (X u)) (hj : r (X j) = r (X w)) :
    r (M.A i j + M.T i w - M.T j u + M.D u w) = 0 := by
  obtain ⟨π, hπi, hπj, hr⟩ :=
    pair_permutation (v := fun x => r (X x)) hij huw hi hj
  simpa only [hπi, hπj] using (M.graph r π hr).2 i j

theorem first (r : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    {i j : σ} (h : r (X i) = r (X j)) :
    r (M.O i) = r (M.O j) := by
  have h₀ := (M.graph r (Equiv.refl σ) (fun _ => rfl)).1 i
  have h₁ := (M.graph r (Equiv.swap i j)
    (swap_fibre (v := fun x => r (X x)) h)).1 i
  rw [Equiv.refl_apply, map_add] at h₀
  rw [Equiv.swap_apply_left, map_add] at h₁
  exact add_left_cancel (h₀.trans h₁.symm)

theorem outside (r : MvPolynomial σ R →ₐ[R] MvPolynomial σ R)
    {i j h : σ} (hi : h ≠ i) (hj : h ≠ j) (hij : r (X i) = r (X j)) :
    r (M.B h i) = r (M.B h j) := by
  have e₁ := M.paired r hi hi rfl rfl
  have e₂ := M.paired r hi hj rfl hij
  simp only [B, map_add, map_sub] at e₁ e₂ ⊢
  linear_combination e₁ - e₂

end MatchingData
end PrimeObstruction
