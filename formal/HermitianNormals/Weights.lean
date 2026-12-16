import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The short-column degree window and the loss in the contact estimates. -/

namespace HermitianNormals
open Module

theorem window {d D m H y z c N : ℕ}
    (split : y + z = d) (bound : H + 4*y ≤ 5*d)
    (degree : m = 4*d + D) (low : m < H)
    (length : c + H = m + m/4) (budget : N = 4*d+2*D) :
    4*y ≤ c ∧ m ≤ N ∧ 4*c + D ≤ N ∧ N + 4*d < 4*H ∧ N/2 + d + z < H := by
  omega

/-- More multipliers than independent tests. -/
theorem multiplier {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (A : V →ₗ[K] W) {N c D : ℕ}
    (budget : 4*c + D ≤ N) (dim : finrank K V + 4*c = N+1)
    (loss : finrank K W ≤ D) :
    ∃ v : V, v ≠ 0 ∧ A v = 0 := by
  have h : A.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by omega)
  obtain ⟨v, hv, vn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨v, vn, hv⟩

/-- Combine the two contact counts before inseparable base change. -/
theorem joint {s κ y : ℕ} (first : s+4*κ+8 ≤ 5*y)
    (second : 4*s+2 ≤ 10*y+3*κ) :
    19*s+32 ≤ 55*y := by
  omega

/-- The strict ratio also holds in the line case. -/
theorem scaled {s y k : ℕ} (pos : 0 < y) (scale : 0 < k)
    (count : s ≤ y ∨ ∃ κ, s+4*κ+8 ≤ 5*y ∧ 4*s+2 ≤ 10*y+3*κ) :
    19*(k*s) < 55*(k*y) := by
  have h : 19*s < 55*y := by
    rcases count with l|⟨κ, h, h'⟩
    · omega
    · have := joint h h'
      omega
  rw [mul_left_comm 19, mul_left_comm 55]
  exact Nat.mul_lt_mul_of_pos_left h scale

theorem final_ratio {H d J E y : ℕ}
    (prim : d + 4*J + E = 13*y)
    (height : H + 15*J + 2*E ≤ 46*y)
    (contact : 19*(J+E) < 55*y) :
    48*H < 191*d := by
  omega

theorem final_exclusion {H d J E y m : ℕ} (deg : 4*d ≤ m)
    (prim : d + 4*J + E = 13*y)
    (height : H + 15*J + 2*E ≤ 46*y)
    (contact : 19*(J+E) < 55*y) :
    H < m := by
  have := final_ratio prim height contact
  omega

end HermitianNormals
