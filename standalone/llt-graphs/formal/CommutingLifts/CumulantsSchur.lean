module
public import CommutingLifts.CumulantsReadout

/-!
# Schur positivity of the monomial Frobenius characteristic without a splitting-field assumption
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

variable {V I : Type*} [Fintype V]

open Virtual
variable {p q : Perm (Fin n) → Prop}

open Module

/-- Vandermonde extraction of the Schur coefficient indexed by a.
The representative chosen by readout is immaterial for weight
functions constant on rearrangements. -/
def extract {R : Type*} [AddCommGroup R] (a : Fin n → ℕ) (f : (V → Fin n) → R) : R :=
  ∑ σ : Perm (Fin n), sign σ • readout a f σ

theorem zero_of_size {R : Type*} [AddCommGroup R] (f : (V → Fin n) → R)
    (hne : (∑ i, a i) ≠ Fintype.card V) : extract a f = 0 := by
  apply sum_eq_zero
  intro σ _
  have e : ¬Nonempty (Labelings V a σ) := by
    rintro ⟨w⟩
    exact hne (w.property.total.symm.trans (mass w.val))
  rw [readout,dite_eq_right e,smul_zero]

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [Module.Finite K M] (μ : Perm V →* Module.End K M)

theorem young_formula (a : Fin n → ℕ) :
    extract a (rank μ) =
    pairing ((action V a pos).perm K) μ - pairing ((action V a neg).perm K) μ := by
  rw [extract,sign_sum,by_rank,by_rank]
  refine congrArg (_ - ·) ?_
  exact sum_congr (univ_eq _ _) fun _ _ => rfl

/-- Positivity for every characteristic-zero representation of S_V,
every alphabet length and every partition including trailing zeros. -/
theorem schur [CharZero K] (ha : Antitone a) : 0 ≤ extract a (rank μ) := by
  by_cases h : (∑ i, a i) = Fintype.card V
  · rw [young_formula]
    exact orient ha h μ
  · rw [zero_of_size _ h]

end Alternant

end Cumulants

end
end CommutingLifts
