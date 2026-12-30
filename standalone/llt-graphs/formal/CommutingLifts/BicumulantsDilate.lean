module
public import CommutingLifts.BicumulantsWeight
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Extracting the two weights and the independent periods from equivariance
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open MvPolynomial Coordinate

namespace Scale
variable {s : ℕ} {K : Type*} [Field K] (A : Scale s)

def power (a b : K) (d : Bi) := a ^ d.1 * b ^ d.2

def dilate (t : Fin s → K) : Pol K s →ₐ[K] Pol K s :=
  aeval fun i => C (t i) * X i

def axes (a b : K) : Fin s → K := fun i => if A.axis i then a else b
def pulse (i : Fin s) (ζ : K) : Fin s → K := fun j => if j = i then ζ else 1

theorem scale_monomial (t : Fin s → K) (m : Fin s →₀ ℕ) (a : K) :
    dilate t (monomial m a) = C (∏ i, t i ^ m i) * monomial m a := by
  rw [dilate,aeval_monomial,monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [mul_pow,prod_mul_distrib,map_prod,map_pow]
  change C a * _ = _
  ring

theorem scale_coeff (t : Fin s → K) (f : Pol K s) (m : Fin s →₀ ℕ) :
    (dilate t f).coeff m = (∏ i, t i ^ m i) * f.coeff m := by
  induction f using MvPolynomial.induction_on' with
  | monomial n a =>
    rw [scale_monomial,coeff_C_mul,coeff_monomial]
    split
    · subst n
      rfl
    · rw [mul_zero,mul_zero]
  | add f g hf hg => rw [map_add,AddMonoidAlgebra.coeff_add,add_apply,hf,hg,
      AddMonoidAlgebra.coeff_add,add_apply,mul_add]

theorem axis_coeff (a b : K) (f : Pol K s) (m : Fin s →₀ ℕ) :
    (dilate (A.axes a b) f).coeff m = power a b (A.mass m) * f.coeff m := by
  rw [scale_coeff,power,mass]
  dsimp only
  rw [← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply congrArg (· * _)
  apply prod_congr rfl
  intro i _
  simp only [axes]
  split <;> simp

theorem pulse_coeff (i : Fin s) (ζ : K) (f : Pol K s) (m : Fin s →₀ ℕ) :
    (dilate (pulse i ζ) f).coeff m = ζ ^ m i * f.coeff m := by
  rw [scale_coeff,prod_eq_single i]
  · simp [pulse]
  · intro j _ hn
    simp [pulse,hn]
  · simp

theorem two_injective [CharZero K] : Function.Injective (fun n : ℕ => (2 : K)^n) := by
  intro a b h
  apply Nat.pow_right_injective (le_refl 2)
  apply (Nat.cast_injective (R := K))
  simpa using h

theorem balanced [CharZero K] (ζ : Fin s → K) (hζ : ∀ i, IsPrimitiveRoot (ζ i) (A.order i))
    {p q : Bi} {f : Pol K s}
    (hh : ∀ a b : K, C (power a b p) * dilate (A.axes a b) f = C (power a b q) * f)
    (hr : ∀ i, dilate (pulse i (ζ i)) f = f) : A.Balanced p q f := by
  intro m hm
  have he (a b : K) : power a b p * power a b (A.mass m) = power a b q := by
    have h := congrArg (fun t : Pol K s => t.coeff m) (hh a b)
    rw [coeff_C_mul,axis_coeff,coeff_C_mul,← mul_assoc] at h
    exact mul_right_cancel₀ hm h
  refine ⟨fun i => ?_,Prod.ext (two_injective (K := K) ?_) (two_injective (K := K) ?_)⟩
  · apply (hζ i).pow_eq_one_iff_dvd (m i) |>.mp
    have h := congrArg (fun t : Pol K s => t.coeff m) (hr i)
    rw [pulse_coeff] at h
    exact mul_right_cancel₀ hm (h.trans (one_mul (f.coeff m)).symm)
  · simpa [power,pow_add] using he 2 1
  · simpa [power,pow_add] using he 1 2

end Scale

end Bicumulants

end
end CommutingLifts
