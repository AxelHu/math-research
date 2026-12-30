module
public import CommutingLifts.Witt
public import CommutingLifts.Product

/-!
# Length-two multiplication in the actual Witt ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WittCoordinates

open WittVector

variable {S : Type*} [CommRing S]

lemma ghost (x : WittVector 2 S) : ghostComponent 1 x = 2 * x.coeff 1 + x.coeff 0 ^ 2 := by
  rw [ghostComponent_apply,wittPolynomial_one]
  simp

private lemma add_integral [IsDomain S] [CharZero S] (x y : WittVector 2 S) :
    (x+y).coeff 1 = x.coeff 1 + y.coeff 1 - x.coeff 0 * y.coeff 0 := by
  have h := map_add (ghostComponent 1) x y
  rw [ghost,ghost,ghost,add_coeff_zero] at h
  apply mul_left_cancel₀ (two_ne_zero (α := S))
  apply add_right_cancel (b := (x.coeff 0 + y.coeff 0)^2)
  rw [h]
  ring

private lemma mul_integral [IsDomain S] [CharZero S] (x y : WittVector 2 S) :
    (x*y).coeff 1 = x.coeff 0 ^ 2 * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ 2 +
      2 * x.coeff 1 * y.coeff 1 := by
  have h := map_mul (ghostComponent 1) x y
  rw [ghost,ghost,ghost,mul_coeff_zero] at h
  apply mul_left_cancel₀ (two_ne_zero (α := S))
  apply add_right_cancel (b := (x.coeff 0 * y.coeff 0)^2)
  rw [h]
  ring

/-- Lift coefficients to a polynomial ring to justify cancellation of 2
in the ghost component. No cancellation is used in the residue field. -/
private def sectionW (x : WittVector 2 S) : WittVector 2 (MvPolynomial S ℤ) :=
  WittVector.mk 2 (fun n => MvPolynomial.X (x.coeff n))

private def evW (S : Type*) [CommRing S] : MvPolynomial S ℤ →+* S :=
  MvPolynomial.eval₂Hom (Int.castRingHom S) id

private lemma reduceW (x : WittVector 2 S) :
    WittVector.map (evW S) (sectionW x) = x := by
  ext n
  rw [map_coeff,sectionW,coeff_mk,evW,MvPolynomial.eval₂Hom_X']
  rfl

variable [CharP S 2]

theorem add_coeff_snd (x y : WittVector 2 S) :
    (x+y).coeff 1 = x.coeff 1 + y.coeff 1 + x.coeff 0 * y.coeff 0 := by
  have he := congrArg (evW S) (add_integral (sectionW x) (sectionW y))
  simp only [map_sub,map_add,map_mul,← map_coeff,reduceW,CharTwo.sub_eq_add] at he
  exact he

theorem mul_coeff_snd (x y : WittVector 2 S) :
    (x*y).coeff 1 = x.coeff 0 ^ 2 * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ 2 := by
  have he := congrArg (evW S) (mul_integral (sectionW x) (sectionW y))
  simp only [map_add,map_mul,map_pow,map_ofNat,← map_coeff,reduceW,
    CharTwo.two_eq_zero,zero_mul,add_zero] at he
  exact he

variable {I : Type*} [Fintype I] [LinearOrder I]

open Sign

omit [CharP S 2] in
private lemma sum_integral [IsDomain S] [CharZero S] (x : I → WittVector 2 S) :
    (∑ i, x i).coeff 1 = (∑ i, (x i).coeff 1) -
      ∑ p ∈ pairs I lt, (x p.1).coeff 0 * (x p.2).coeff 0 := by
  have hz : (∑ i, x i).coeff 0 = (∑ i, (x i).coeff 0) := by
    let f : WittVector 2 S →+ S := {
      toFun := fun u => u.coeff 0
      map_zero' := zero_coeff _ _ _
      map_add' := add_coeff_zero }
    exact map_sum f x Finset.univ
  have h := map_sum (ghostComponent 1) x Finset.univ
  simp only [ghost,hz,Finset.sum_add_distrib,← Finset.mul_sum] at h
  apply mul_left_cancel₀ (two_ne_zero (α := S))
  apply add_right_cancel (b := (∑ i, (x i).coeff 0)^2)
  rw [h,sum_square]
  ring

theorem sum_coeff_snd (x : I → WittVector 2 S) :
    (∑ i, x i).coeff 1 = (∑ i, (x i).coeff 1) +
      ∑ p ∈ pairs I lt, (x p.1).coeff 0 * (x p.2).coeff 0 := by
  have he := congrArg (evW S) (sum_integral (fun i => sectionW (x i)))
  simp only [map_sub,map_sum,map_mul,← map_coeff,reduceW,CharTwo.sub_eq_add] at he
  exact he

end WittCoordinates

end
end CommutingLifts
