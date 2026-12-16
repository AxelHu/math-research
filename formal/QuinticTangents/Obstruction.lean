import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Truncation by residue class in Section 4, and the resulting
linear-algebra rank estimate. -/

namespace QuinticTangents
open Module LinearMap Finset
variable {K V W : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def convolution (M : ℕ → V →ₗ[K] W) (v : ℕ → V) (j : ℕ) : W :=
  ∑ p ∈ antidiagonal j, M p.1 (v p.2)

/-- Keep just the right-hand coefficients in degree zero modulo four. -/
def lane (v : ℕ → V) (i : ℕ) := if 4 ∣ i then v i else 0

theorem projected (M : ℕ → V →ₗ[K] W) (v : ℕ → V) (j : ℕ)
    (supp : ∀ i, ¬4 ∣ i → M i = 0) :
    convolution M (lane v) j = if 4 ∣ j then convolution M v j else 0 := by
  unfold convolution
  split
  next h =>
    refine sum_congr rfl ?_
    intro p hp
    have he := mem_antidiagonal.mp hp
    by_cases q : 4 ∣ p.1
    · have := show 4 ∣ p.2 by omega
      simp [lane, this]
    · simp [supp _ q]
  next h =>
    refine sum_eq_zero ?_
    intro p hp
    have he := mem_antidiagonal.mp hp
    by_cases q : 4 ∣ p.1
    · have := show ¬4 ∣ p.2 by omega
      simp [lane, this]
    · simp [supp _ q]

/-- Residual coefficients through the critical degree vanish after
projection, when the critical degree is not divisible by four. -/
theorem through_order (M : ℕ → V →ₗ[K] W) (v : ℕ → V) {ν : ℕ}
    (supp : ∀ i, ¬4 ∣ i → M i = 0) (index : ¬4 ∣ ν)
    (lower : ∀ j < ν, convolution M v j = 0) :
    ∀ j ≤ ν, convolution M (lane v) j = 0 := by
  intro j hj
  rw [projected M v j supp]
  split
  next h => exact lower j (by omega)
  next => rfl

/-- The right kernel has lost at most D dimensions; the obstruction
on this part lands in the annihilator of the left lifts, of dimension
at most E. -/
theorem obstruction_rank [FiniteDimensional K V] [FiniteDimensional K W]
    (B : V →ₗ[K] W) (P : Submodule K V) (Q : Submodule K W) {D E : ℕ}
    (hp : finrank K V ≤ finrank K P + D)
    (hq : finrank K Q ≤ E)
    (vanish : ∀ x ∈ P, B x ∈ Q) :
    finrank K B.range ≤ D + E := by
  obtain ⟨C, hc⟩ := P.exists_isCompl
  have a := Submodule.finrank_add_eq_of_isCompl hc
  have b : P.map B ≤ Q := by
    rintro _ ⟨x, hx, rfl⟩
    exact vanish x hx
  have c := Submodule.finrank_mono b
  have d := Submodule.finrank_map_le B C
  have e := Submodule.finrank_sup_add_finrank_inf_eq (P.map B) (C.map B)
  rw [← Submodule.map_sup, hc.sup_eq_top, Submodule.map_top] at e
  omega

end QuinticTangents
