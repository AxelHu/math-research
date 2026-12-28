module
public import CommutingLifts.CumulantsIntertwiner
public import CommutingLifts.CumulantsGraded

/-!
# Equivariance through alternation, internal division and diagram substitution
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid
open Equiv Matrix MvPolynomial ColorTable Restrictions PairTable Elimination Degree Coordinate
open scoped Classical

variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s : ℕ}

open Stock Finset

variable {L M K : Type*} [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K] {A : Stock V L} {B : Stock V M} [Fintype A.Word]
    {P : Matrix B.Word A.Word K}

omit [Fintype C] [Fintype T] [IsDomain K] [UniqueFactorizationMonoid K] in
theorem move_alt (g : Grid V C T) (h : A.Natural B P) (f : A.Word → MvPolynomial V K)
    (y : B.Word) :
    g.alt B (actOn (A := A) (B := B) P f) y =
      ∑ x, MvPolynomial.C (P y x) * g.alt A f x := by
  simp only [g.expand, h.move, column, map_sum, map_mul, aeval_C, algebraMap_eq,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro τ _
  rw [mul_left_comm]

omit [Fintype T] in
theorem move_project (g : Grid V C T) (h : A.Natural B P) {f : A.Word → MvPolynomial V K}
    (hf : A.Spl (g.graph ⊥) f) :
    g.project B (actOn (A := A) (B := B) P f) = P.map MvPolynomial.C *ᵥ g.project A f := by
  funext y
  let q (x : A.Word) := g.quotient (g.alt A f x)
  have he : g.alt B (actOn (A := A) (B := B) P f) y =
      g.denominator K * ∑ x, MvPolynomial.C (P y x) * q x := by
    rw [g.move_alt h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_left_comm (g.denominator K)]
    exact congrArg ((MvPolynomial.C (P y x)) * ·) (g.recover _ (g.internal_dvd A hf x))
  rw [project,he,g.cancel, map_sum, mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_mul]
  simp only [diagram,aeval_C,algebraMap_eq,Matrix.map_apply,q,project]

end Grid

end Cumulants

end
end CommutingLifts
