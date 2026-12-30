module

public import CommutingLifts.NestedIdealsExtra
public import Mathlib.RingTheory.Ideal.Operations

/-!
# What a larger power of the selected x contributes

The coefficient ring contains the y variables. For the outer polynomial
ring in x, membership in the actual ideal (xᵢ,yᵢ)^a forces a yᵢ-power
at every x-coefficient. This gives exactly the extra power at a marked
reading when a larger exponent of the new selected x is used.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

abbrev XYRing (ι R : Type*) [CommRing R] := MvPolynomial ι (YRing ι R)

/-- The ideal of coincidence of i with the marked point at the origin. -/
def marked (i : ι) (R : Type*) [CommRing R] : Ideal (XYRing ι R) :=
  Ideal.span {X i, C (X i)}

theorem marked_coeff {i : ι} {a : ℕ} {P : XYRing ι R}
    (hp : P ∈ marked i R ^ a) (d : ι →₀ ℕ) :
    X i ^ (a - d i) ∣ P.coeff d := by
  induction a generalizing P d with
  | zero => rw [Nat.zero_sub,pow_zero]; exact one_dvd _
  | succ a ih =>
    rw [pow_succ,marked,Ideal.span_insert,Ideal.mul_sup] at hp
    obtain ⟨_,hA0,_,hB0,rfl⟩ := Submodule.mem_sup.mp hp
    obtain ⟨A,hA,rfl⟩ := Ideal.mem_mul_span_singleton.mp hA0
    obtain ⟨B,hB,rfl⟩ := Ideal.mem_mul_span_singleton.mp hB0
    rw [← Ideal.span_insert] at hA hB
    rw [AddMonoidAlgebra.coeff_add]
    apply dvd_add
    · rw [coeff_mul_X']
      split_ifs with h
      · have e := ih hA (d - Finsupp.single i 1)
        rw [Finsupp.tsub_apply,Finsupp.single_eq_same] at e
        have hi := Finsupp.mem_support_iff.mp h
        rw [show a+1 - d i = a - (d i - 1) by omega]
        exact e
      · exact dvd_zero _
    · rw [mul_comm B,coeff_C_mul]
      apply dvd_trans (pow_dvd_pow _ (show a+1 - d i ≤ (a-d i)+1 by omega))
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih hB d)

/-- Multiplication by a selected monomial and an arbitrary y-coefficient. -/
def shifted (i : ι) (k : ℕ) (c : YRing ι R) (P : XYRing ι R) : XYRing ι R :=
  C c * (X i ^ k * P)

theorem same_shift (i : ι) (k : ℕ) (c : YRing ι R) (P : XYRing ι R) (d : ι →₀ ℕ) :
    (shifted i k c P).coeff (Finsupp.single i k + d) = P.coeff d * c := by
  rw [shifted,coeff_C_mul,X_pow_eq_monomial,coeff_monomial_mul,one_mul,mul_comm]

theorem larger_zero {i : ι} {k l : ℕ} (hkl : k < l)
    (c : YRing ι R) (P : XYRing ι R) {d : ι →₀ ℕ} (hd : d i = 0) :
    (shifted i l c P).coeff (Finsupp.single i k + d) = 0 := by
  have h : ¬ Finsupp.single i l ≤ Finsupp.single i k + d := by
    rw [Finsupp.single_le_iff,add_apply,Finsupp.single_eq_same,hd,add_zero]
    exact Nat.not_le.mpr hkl
  rw [shifted,coeff_C_mul,X_pow_eq_monomial (e := l),coeff_monomial_mul',ite_eq_right h,mul_zero]

theorem larger_marked {i : ι} {k l a : ℕ} (hkl : k < l)
    (c : YRing ι R) {P : XYRing ι R} (hp : P ∈ marked i R ^ a)
    {d : ι →₀ ℕ} (hd : d i ≤ a) :
    X i ^ ((a - d i) + 1) ∣ (shifted i l c P).coeff (Finsupp.single i k + d) := by
  rw [shifted,coeff_C_mul,X_pow_eq_monomial (e := l),coeff_monomial_mul']
  apply dvd_mul_of_dvd_right
  split_ifs with h
  · rw [one_mul]
    apply dvd_trans _ (marked_coeff hp _)
    apply pow_dvd_pow
    rw [Finsupp.tsub_apply,add_apply,Finsupp.single_eq_same,Finsupp.single_eq_same]
    rw [Finsupp.single_le_iff,add_apply,Finsupp.single_eq_same] at h
    omega
  · exact dvd_zero _

end
end CommutingLifts.NestedIdeals
