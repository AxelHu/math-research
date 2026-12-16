import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination

/-! The polynomial divisibility and degree arguments in the comparison
of the two kernels. Polynomials are written in an affine coordinate
with a general origin at infinity, to realize the indicated degrees. -/
namespace QuinticScales
open Polynomial

variable {k : Type*} [Field k]

theorem square_vanish (J N : k[X]) (dvd : J^2 ∣ N)
    (lt : N.natDegree < 2*J.natDegree) : N=0 := by
  by_contra h
  have hh := natDegree_le_of_dvd dvd h
  rw [natDegree_pow] at hh
  exact lt.not_ge hh

theorem fourth_compare (γ δ A B : k[X]) (cop : IsCoprime γ δ) (nz : δ ≠ 0)
    (sum : γ^4*A + δ^4*B = 0)
    (lt : A.natDegree < 4*δ.natDegree) : A=0 ∧ B=0 := by
  have cop₂ := (cop.mul_left cop).mul_right (cop.mul_left cop)
  have cop₄ : IsCoprime (γ^4) (δ^4) := by
    rw [show γ^4 = γ*γ*(γ*γ) by ring,show δ^4=δ*δ*(δ*δ) by ring]
    exact (cop₂.mul_left cop₂).mul_right (cop₂.mul_left cop₂)
  have dvd : δ^4 ∣ A := cop₄.symm.dvd_of_dvd_mul_left (by
    rw [eq_neg_of_add_eq_zero_left sum]
    exact dvd_neg.mpr (dvd_mul_right _ _))
  have z : A=0 := by
    by_contra h
    have d := natDegree_le_of_dvd dvd h
    rw [natDegree_pow] at d
    exact lt.not_ge d
  rw [z,mul_zero,zero_add] at sum
  exact ⟨z,(mul_eq_zero.mp sum).resolve_left (pow_ne_zero _ nz)⟩

theorem align (γ δ J I cY cZ aY aZ U : k[X])
    (cop : IsCoprime γ δ) (nz : δ ≠ 0)
    (hc : γ^4*cY+δ^4*cZ = I*U)
    (ha : γ^4*aY+δ^4*aZ = J^2*U)
    (hcdeg : 2*J.natDegree+cY.natDegree < 4*δ.natDegree)
    (hadeg : I.natDegree+aY.natDegree < 4*δ.natDegree) :
    J^2*cY=I*aY ∧ J^2*cZ=I*aZ := by
  have eq : γ^4*(J^2*cY-I*aY)+δ^4*(J^2*cZ-I*aZ) = 0 := by
    linear_combination J^2*hc-I*ha
  have lt : (J^2*cY-I*aY).natDegree < 4*δ.natDegree := by
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt
    · apply lt_of_le_of_lt natDegree_mul_le
      rwa [natDegree_pow]
    · exact lt_of_le_of_lt natDegree_mul_le hadeg
  obtain ⟨h₁,h₂⟩ := fourth_compare _ _ _ _ cop nz eq lt
  exact ⟨sub_eq_zero.mp h₁,sub_eq_zero.mp h₂⟩

theorem weights (m H y z d D g a b l : ℤ)
    (lo : m < H) (sy : 0 ≤ y) (sg : 0 ≤ g) (sD : 0 ≤ D)
    (sa : 0 < a) (sb : 0 < b)
    (dd : d=y+z) (dm : m=4*d+D) (dh : H=5*d-4*y-g)
    (ll : l ≤ 2*m-4*d+4*y-4*a) :
    4*d-4*H+2*D-2 < -4*d ∧
    2*m < 2*(2*H-4*d) ∧
    H+4*y+2*D-2*b < 4*(H-z) ∧
    2*(2*H-4*d-2*a) + (2*m-4*d+4*y-2*b-H) < 4*(H-z) ∧
    (2*H-4*d-2*b)+(H+2*m-8*d+4*y-4*a) < 4*(H-z) ∧
    l<8*d ∧
    2*m-5*H+(2*H-4*d-2*b)+(H+l-4*d)<0 := by omega

end QuinticScales
