import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Scale normalizations before taking residue, and the binomial
coefficient detecting the lowest nonzero bit. -/
namespace QuinticScales

variable {R : Type*} [CommRing R]

theorem at_one (p x : R) :
    (p+2*x)^4-p^4 = 8*(p^3*x+3*p^2*x^2+4*p*x^3+2*x^4) := by ring

theorem at_half (p x e : R) (he : e^2=2) :
    (p+e*x)^4-p^4 = 4*(e*p^3*x+3*p^2*x^2+2*e*p*x^3+x^4) := by
  linear_combination (6*p^2*x^2+4*e*p*x^3+(e^2+2)*x^4)*he

theorem binomial_lane (i r : ℕ) :
    Nat.choose (2^r*(2*i+1)) (2^r) ≡ 1 [MOD 2] := by
  induction r with
  | zero =>
    simp only [pow_zero, one_mul, Nat.choose_one_right]
    unfold Nat.ModEq; omega
  | succ r ih =>
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
      (p:=2) (n:=2^(r+1)*(2*i+1)) (k:=2^(r+1))
    rw [pow_succ', mul_assoc] at h ⊢
    rw [show (2*(2^r*(2*i+1)))%2 = 0 by omega, show (2*2^r)%2=0 by omega,
      show (2*(2^r*(2*i+1)))/2=2^r*(2*i+1) by omega,show (2*2^r)/2=2^r by omega,
      Nat.choose_self,one_mul] at h
    exact h.trans ih

theorem binomial_cutoff (n r : ℕ) (h : ¬2^r ∣ n) :
    ∃ j, j < 2^r ∧ 0 < j ∧ Nat.choose n j ≡ 1 [MOD 2] := by
  induction r generalizing n with
  | zero => simp at h
  | succ r ih =>
    by_cases he : n % 2 = 0
    · rw [pow_succ'] at h ⊢
      have e : n=2*(n/2) := by omega
      have hn : ¬2^r ∣ n/2 := fun hd => h (e.symm ▸ Nat.mul_dvd_mul_left 2 hd)
      obtain ⟨j,hj,hp,hc⟩ := ih _ hn
      refine ⟨2*j,by omega,by omega,?_⟩
      have m := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (p:=2) (n:=n) (k:=2*j)
      rw [he,show (2*j)%2=0 by omega,show (2*j)/2=j by omega,Nat.choose_self,one_mul] at m
      exact m.trans hc
    · have h1 : 0 < (2:ℕ)^r := by positivity
      refine ⟨1,by rw [pow_succ']; omega,by decide,?_⟩
      have u := binomial_lane (n/2) 0
      rw [show 2^0*(2*(n/2)+1)=n by simp; omega] at u
      exact u

theorem strict_lane (j d c z l : ℤ) (hj : j < d) (hc : 0 < c)
    (h : l ≤ z+j*c) : l-d*c < z := by
  have u := mul_lt_mul_of_pos_right hj hc
  omega

end QuinticScales
