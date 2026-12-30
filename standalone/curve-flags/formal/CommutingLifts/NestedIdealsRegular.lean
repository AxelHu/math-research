module

public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Regular linear factors over the coefficient ring

For the independence argument of Section 4 one can avoid passing to
a field. Distinct variable differences act injectively on the whole
polynomial ring. They still do so after setting one variable to zero.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

abbrev YRing (ι R : Type*) [CommRing R] := MvPolynomial ι R

theorem cancel_zero {A : Type*} [CommRing A] {a b : A}
    (ha : IsLeftRegular a) (h : a * b = 0) : b = 0 :=
  ha (h.trans (mul_zero a).symm)

def translate (i : ι) (p : YRing ι R) : YRing ι R →+* YRing ι R :=
  eval₂Hom C (fun j => if j = i then X i + p else X j)

theorem shift_back {i j : ι} (hne : i ≠ j) (p : YRing ι R) :
    translate i (-X j) (translate i (X j) p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [translate,eval₂Hom_C]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | mul_X a k ha =>
    rw [map_mul,map_mul,ha]
    by_cases hk : k = i
    · subst k
      simp [translate,eval₂Hom_X',hne.symm]
    · simp [translate,eval₂Hom_X',hk]

theorem regular_diff {i j : ι} (hne : i ≠ j) :
    IsLeftRegular (X i - X j : YRing ι R) := by
  intro a b he
  have hf := congrArg (translate i (X j)) he
  have hs : translate i (X j : YRing ι R) (X i - X j) = X i := by
    simp [translate,hne.symm]
  rw [map_mul,map_mul,hs] at hf
  have h := congrArg (translate i (-X j)) (isRegular_X.left hf)
  rw [shift_back hne,shift_back hne] at h
  exact h

/-- Specialization at yᵢ = 0, retaining the same ambient ring. -/
def eraseAt (i : ι) : YRing ι R →+* YRing ι R :=
  eval₂Hom C (fun j => if j = i then 0 else X j)

theorem erase_variable (i : ι) : eraseAt i (X i : YRing ι R) = 0 := by
  rw [eraseAt,eval₂Hom_X',ite_eq_left rfl]

theorem erase_other {i j : ι} (h : j ≠ i) : eraseAt i (X j : YRing ι R) = X j := by
  simp only [eraseAt,eval₂Hom_X',ite_eq_right h]

theorem regular_erased_diff (k : ι) {i j : ι} (hne : i ≠ j) :
    IsLeftRegular (eraseAt k (X i - X j : YRing ι R)) := by
  rw [map_sub]
  by_cases hi : i = k
  · subst k
    rw [erase_variable,erase_other hne.symm,zero_sub]
    intro a b he
    change -X j * a = -X j * b at he
    rw [neg_mul,neg_mul,neg_inj] at he
    exact isRegular_X.left he
  · rw [erase_other hi]
    by_cases hj : j = k
    · subst k
      rw [erase_variable,sub_zero]
      exact isRegular_X.left
    · rw [erase_other hj]
      exact regular_diff hne

theorem erase_divides (i : ι) (p : YRing ι R) :
    X i ∣ p - eraseAt i p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eraseAt,eval₂Hom_C,sub_self]; exact dvd_zero _
  | add a b ha hb => rw [map_add,add_sub_add_comm]; exact dvd_add ha hb
  | mul_X a j ha =>
    rw [map_mul]
    by_cases h : j = i
    · subst j
      rw [erase_variable,mul_zero,sub_zero]
      exact dvd_mul_left _ _
    · rw [erase_other h,← sub_mul]
      exact dvd_mul_of_dvd_left ha _

theorem support_positive {i : ι} {p : YRing ι R} (he : eraseAt i p = 0)
    {d : ι →₀ ℕ} (hd : d ∈ p.support) : 0 < d i := by
  have h := erase_divides i p
  rw [he,sub_zero] at h
  obtain ⟨a,rfl⟩ := h
  by_contra! hz
  have hh : i ∉ d.support := by
    simpa only [Finsupp.mem_support_iff,not_not] using Nat.eq_zero_of_le_zero hz
  exact mem_support_iff.mp hd (by rw [coeff_X_mul',ite_eq_right hh])

end
end CommutingLifts.NestedIdeals
