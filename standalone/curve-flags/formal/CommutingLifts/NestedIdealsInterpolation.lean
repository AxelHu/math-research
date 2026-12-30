module

public import CommutingLifts.NestedIdealsPivot
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Interpolation for the extra column over arbitrary rings

The roots are variables yᵢ, and not specializations to numerical
points. Pairwise differences are regular, so the root conditions
can be removed one at a time even over rings with zero divisors.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

abbrev Column (ι R : Type*) [CommRing R] := Polynomial (YRing ι R)

/-- Monic polynomial with the required zero slots. -/
def rootProduct (Z : Finset ι) (R : Type*) [CommRing R] : Column ι R :=
  ∏ i ∈ Z, (Polynomial.X - Polynomial.C (X i))

theorem rootProduct_dvd {Z : Finset ι} {H : Column ι R}
    (hz : ∀ i ∈ Z, H.eval (X i) = 0) : rootProduct Z R ∣ H := by
  induction Z using Finset.induction_on generalizing H with
  | empty => simp [rootProduct]
  | @insert i Z hi ih =>
    have hroot : Polynomial.X - Polynomial.C (X i) ∣ H :=
      Polynomial.dvd_iff_isRoot.mpr (hz i (mem_insert_self i Z))
    obtain ⟨P,hP⟩ := hroot
    have hq : rootProduct Z R ∣ P := by
      apply ih
      intro j hj
      have e := hz j (mem_insert_of_mem hj)
      rw [hP,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at e
      exact cancel_zero (regular_diff (show j ≠ i by rintro rfl; exact hi hj)) e
    rw [rootProduct,prod_insert hi,hP]
    exact mul_dvd_mul_left _ hq

/-- A column of degree at most z vanishing at the z slots is determined
by its coefficient of degree z, including when z is zero. -/
theorem interpolate {Z : Finset ι} {H : Column ι R}
    (hz : ∀ i ∈ Z, H.eval (X i) = 0) (hdeg : H.natDegree ≤ Z.card) :
    H = Polynomial.C (H.coeff Z.card) * rootProduct Z R := by
  cases subsingleton_or_nontrivial R with
  | inl hs => exact Subsingleton.elim _ _
  | inr hn =>
    have hm : (rootProduct Z R).Monic := Polynomial.monic_prod_X_sub_C _ _
    have hd : (rootProduct Z R).natDegree = Z.card :=
      Polynomial.natDegree_finsetProd_X_sub_C_eq_card _ _
    have he := Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
      hm (rootProduct_dvd hz) (hdeg.trans hd.ge)
    have htop : (rootProduct Z R).coeff Z.card = 1 := by
      rw [← hd, Polynomial.coeff_natDegree]
      exact hm
    have hc := congrArg (fun P : Column ι R => P.coeff Z.card) he
    change H.coeff Z.card = (Polynomial.C H.leadingCoeff * rootProduct Z R).coeff Z.card at hc
    rw [Polynomial.coeff_C_mul,htop,mul_one] at hc
    rw [hc]
    exact he

theorem extra_root {Z : Finset ι} {i : ι} {H : Column ι R}
    (hz : ∀ j ∈ Z, H.eval (X j) = 0) (hdeg : H.natDegree ≤ Z.card)
    (hi : i ∉ Z) (he : eraseAt i (H.eval (X i)) = 0) :
    eraseAt i (H.coeff Z.card) = 0 := by
  rw [interpolate hz hdeg,Polynomial.eval_mul,Polynomial.eval_C,map_mul,mul_comm] at he
  refine cancel_zero ?_ he
  rw [rootProduct,Polynomial.eval_prod,map_prod]
  apply IsLeftRegular.prod
  intro j hj
  rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  exact regular_erased_diff i (show i ≠ j by rintro rfl; exact hi hj)

end
end CommutingLifts.NestedIdeals
