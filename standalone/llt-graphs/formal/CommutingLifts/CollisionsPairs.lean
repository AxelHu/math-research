module
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Reconstruction from pair matrices by adjugates
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

namespace Pairs
open Matrix

variable {R I P : Type*} [CommRing R] [IsDomain R] [Fintype I] [DecidableEq I]

/-- Columns are generators in a common completely separated target. -/
def Contains (A : Matrix I I R) (x : I → R) : Prop :=
  ∃ v, A *ᵥ v = x

theorem cancel_vec {A : Matrix I I R} (ha : A.det ≠ 0) :
    Function.Injective A.mulVec := by
  intro u v h
  have he := congrArg (fun z => A.adjugate *ᵥ z) h
  rw [mulVec_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, smul_mulVec,
    one_mulVec, one_mulVec] at he
  exact smul_right_injective _ ha he

theorem cancel {A B C : Matrix I I R} (ha : A.det ≠ 0) (h : A * B = A * C) :
    B = C := by
  apply Matrix.mulVec_injective
  funext x
  apply cancel_vec ha
  rw [mulVec_mulVec, mulVec_mulVec, h]

theorem contains_iff {A : Matrix I I R} (ha : A.det ≠ 0) (x : I → R) :
    Contains A x ↔ ∀ i, A.det ∣ (A.adjugate *ᵥ x) i := by
  constructor
  · rintro ⟨v, rfl⟩ i
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    exact ⟨v i, rfl⟩
  · intro hd
    choose v hv using hd
    have he : A.adjugate *ᵥ x = A.det • v := funext hv
    refine ⟨v, ?_⟩
    have hh := congrArg (fun z => A *ᵥ z) he
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mulVec_smul] at hh
    exact smul_right_injective _ ha hh.symm

omit [IsDomain R] in
theorem member_factor {A B T : Matrix I I R} (hf : A = B * T) (x : I → R)
    (hx : Contains B x) (i : I) : B.det ∣ (A.adjugate *ᵥ x) i := by
  obtain ⟨v, rfl⟩ := hx
  rw [hf, adjugate_mul_distrib, ← mulVec_mulVec, mulVec_mulVec v B.adjugate B,
    adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul]
  exact ⟨(T.adjugate *ᵥ v) i, rfl⟩

/-- No Bezout identity between different linear forms is required. -/
theorem reconstruct [DecompositionMonoid R] [Fintype P]
    (A : Matrix I I R) (B : P → Matrix I I R)
    (ha : A.det ≠ 0) (hf : ∀ p, ∃ T, A = B p * T)
    (split : A.det ∣ ∏ p, (B p).det)
    (sep : ∀ p q, p ≠ q → IsRelPrime (B p).det (B q).det)
    (x : I → R) : Contains A x ↔ ∀ p, Contains (B p) x := by
  constructor
  · rintro ⟨v, rfl⟩ p
    obtain ⟨T, h⟩ := hf p
    exact ⟨T *ᵥ v, by rw [mulVec_mulVec, ← h]⟩
  · intro hx
    apply (contains_iff ha x).mpr
    intro i
    apply split.trans
    apply Finset.prod_dvd_of_isRelPrime
    · exact fun p _ q _ hpq => sep p q hpq
    · intro p _
      obtain ⟨T, h⟩ := hf p
      exact member_factor h x (hx p) i

end Pairs

end Collisions

end
end CommutingLifts
