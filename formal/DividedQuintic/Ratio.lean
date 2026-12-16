import DividedQuintic.Cartier
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.FieldSimp

/-! Wronskian divisibility and the algebraic upgrade to a fourth-power ratio. -/

namespace DividedQuintic
open Polynomial

theorem wronskian_dvd {R : Type*} [CommRing R]
    (a b u v du dv r s H : R)
    (coprime : a*r+b*s=1)
    (h : H ∣ a*u+b*v) (dh : H ∣ a*du+b*dv) :
    H ∣ u*dv-v*du := by
  calc
    H ∣ (a*u+b*v)*(r*dv-s*du) + (a*du+b*dv)*(s*u-r*v) :=
      dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left dh _)
    _ = (a*r+b*s)*(u*dv-v*du) := by ring
    _ = _ := by rw [coprime,one_mul]

theorem wronskian {F : Type*} [Field F]
    (a b u v du dv r s H : F[X])
    (coprime : a*r+b*s=1)
    (h : H ∣ a*u+b*v) (dh : H ∣ a*du+b*dv)
    (gap : (u*dv-v*du).natDegree < H.natDegree) :
    u*dv = v*du := by
  have dvd := wronskian_dvd a b u v du dv r s H coprime h dh
  by_contra hne
  exact (not_lt_of_ge (natDegree_le_of_dvd dvd (sub_ne_zero.mpr hne))) gap

namespace Odd
variable {F : Type*} [Field F] [CharP F 2] {t : F} (L : Odd F t)

omit [CharP F 2] in
theorem square_ratio (x y : F) (ny : y ≠ 0)
    (wr : x*(L.take y)^2 = y*(L.take x)^2) :
    ∃ d : F, x=y*d^2 := by
  by_cases hz : L.take y = 0
  · have hx : L.take x = 0 := by
      rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero] at wr
      have hz' := (mul_eq_zero.mp wr.symm).resolve_left ny
      exact eq_zero_of_pow_eq_zero hz'
    obtain ⟨a,ha⟩ := L.split x
    obtain ⟨b,hb⟩ := L.split y
    simp only [hx,hz,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at ha hb
    have nb : b ≠ 0 := by
      intro h
      rw [h,zero_pow (by decide : 2 ≠ 0)] at hb
      exact ny hb
    refine ⟨a/b,?_⟩
    rw [ha,hb]
    field_simp
  · refine ⟨L.take x / L.take y,?_⟩
    rw [div_pow,← mul_div_assoc,← wr,mul_div_cancel_right₀ _ (pow_ne_zero 2 hz)]

/-- Inputs: binary extraction, a zero Wronskian, the linear relation
and its derivative, and the two columns of the divided chart. -/
theorem projective {a b j : F} (K : F) (prod : a*b = K^2+t*j^2)
    (hj : j ≠ 0) (theta G V : F) (eqn : theta = j^2*(a*G^8+b*V^2))
    (hg : G ≠ 0) (nt : theta ≠ 0) (x y r s p q : F)
    (lin : theta=r*x+s*y)
    (der : (L.take theta)^2=r*(L.take x)^2+s*(L.take y)^2)
    (wr : x*(L.take y)^2 = y*(L.take x)^2)
    (zero₁ : L.third (b*x) = 0) (zero₂ : L.third (b*y) = 0)
    (col₁ : L.third (a*x) = p) (col₂ : L.third (a*y) = q) :
    x*q^4 = y*p^4 := by
  have ex : x*(L.take theta)^2=theta*(L.take x)^2 := by
    rw [der,lin]
    calc
      _ = r*x*(L.take x)^2+s*(x*(L.take y)^2) := by ring
      _ = _ := by rw [wr]; ring
  have ey : y*(L.take theta)^2=theta*(L.take y)^2 := by
    rw [der,lin]
    calc
      _ = r*(y*(L.take x)^2)+s*y*(L.take y)^2 := by ring
      _ = _ := by rw [← wr]; ring
  obtain ⟨u,hu⟩ := L.square_ratio _ _ nt ex
  obtain ⟨v,hv⟩ := L.square_ratio _ _ nt ey
  exact L.ratio K prod hj theta G V eqn hg x y u v p q hu hv zero₁ zero₂ col₁ col₂

end Odd
end DividedQuintic
