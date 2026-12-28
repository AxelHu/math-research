module
public import CommutingLifts.CumulantsLeading

/-!
# Existence and uniqueness of the bialternant expansion over the coefficient ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Equiv Finset
open scoped Classical
variable {n : ℕ} {a : Fin n → ℕ} {σ τ : Perm (Fin n)}

open MvPolynomial
variable {R : Type*} [CommRing R]

/-- A finite set of candidate shapes extracted from actual support. -/
def shapes (P : MvPolynomial (Fin n) R) : Finset (Fin n → ℕ) :=
  (P.support.image reduce).filter Antitone

theorem shape_of_coeff (P : MvPolynomial (Fin n) R) (ha : Antitone a)
    (h : P.coeff (shifted a) ≠ 0) : a ∈ shapes P :=
  mem_filter.mpr ⟨mem_image.mpr ⟨shifted a,MvPolynomial.mem_support_iff.mpr h,
    reduce_shift a⟩,ha⟩

theorem projected (P : MvPolynomial (Fin n) R) (ha : Antitone a) :
    (∑ b ∈ shapes P, C (P.coeff (shifted b)) * minor R b).coeff (shifted a) =
      P.coeff (shifted a) := by
  rw [MvPolynomial.coeff_sum,sum_eq_single a]
  · rw [coeff_C_mul,dual ha ha,ite_eq_left rfl,mul_one]
  · intro b hb hne
    rw [coeff_C_mul,dual ha (mem_filter.mp hb).2,ite_eq_right hne,mul_zero]
  · intro h
    have he : P.coeff (shifted a) = 0 := by
      by_contra hne
      exact h (shape_of_coeff P ha hne)
    rw [coeff_C_mul,he,zero_mul]

theorem sum_skew (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → R) :
    SkewSym (∑ b ∈ s, C (c b) * minor R b) := by
  intro i j h
  rw [map_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro b _
  rw [map_mul,rename_C,minor,minor_skew _ i j h,mul_neg]

theorem symmetric_skew {F : MvPolynomial (Fin n) R} (h : Symmetric F) :
    SkewSym (vandermonde R n * F) := by
  intro i j e
  rw [map_mul,h,vandermonde,minor_skew _ i j e,neg_mul]

/-- The actual bialternant expansion. It is stated after multiplication
by Δ and requires no construction of a rational-function ring. -/
theorem reconstruct [IsDomain R] [CharZero R] {F : MvPolynomial (Fin n) R}
    (hf : Symmetric F) :
    vandermonde R n * F = ∑ b ∈ shapes (vandermonde R n * F),
      C (schurCoeff b F) * minor R b := by
  let P := vandermonde R n * F
  let Q := ∑ b ∈ shapes P, C (P.coeff (shifted b)) * minor R b
  have hp : SkewSym P := symmetric_skew hf
  have hq : SkewSym Q := sum_skew _ _
  change P = Q
  apply sub_eq_zero.mp
  apply determined
  · intro i j h
    rw [map_sub,hp i j h,hq i j h,neg_sub_neg,neg_sub]
  · intro b hb
    change P.coeff (shifted b) - Q.coeff (shifted b) = 0
    exact sub_eq_zero.mpr (projected P hb).symm

end Alternant

end Cumulants

end
end CommutingLifts
