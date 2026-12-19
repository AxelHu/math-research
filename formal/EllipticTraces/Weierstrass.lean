import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Submodule.Basic

/-! The two low pole orders in the linear syzygy calculation. -/
namespace EllipticTraces

section Equation
variable {R : Type*} [CommRing R]

def bracket (f g df dg : R) : R := g*df - 2*f*dg

theorem respects (x y A : R) :
    2*y*(3*x^2+A) - (3*x^2+A)*(2*y) = 0 := by ring

theorem square_syzygy (u du : R) : bracket (u*u) u (du*u+u*du) du = 0 := by
  unfold bracket
  ring

theorem first_two (x y A B : R) (h : y^2 = x^3 + A*x + B) :
    let dx := 2*y
    let dy := 3*x^2+A
    5*bracket y x dy dx + (dx*y+x*dy) = -12*A*x - 18*B ∧
    7*bracket y (x^2) dy (2*x*dx) + 5*(2*x*dx*y+x^2*dy) + 8*A*dy =
      -36*B*x + 8*A^2 := by
  dsimp only [bracket]
  constructor
  · linear_combination -18 * h
  · linear_combination -36*x * h

theorem determinant (A B : R) :
    (-12*A)*(8*A^2) - (-18*B)*(-36*B) = -24*(4*A^3+27*B^2) := by ring
end Equation

section Span
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- The two identities produce both missing basis vectors in the image. -/
theorem low_orders (A B : K) (h : 4*A^3+27*B^2 ≠ 0)
    (S : Submodule K V) (x c : V)
    (h₁ : (-12*A) • x + (-18*B) • c ∈ S)
    (h₂ : (-36*B) • x + (8*A^2) • c ∈ S) :
    x ∈ S ∧ c ∈ S := by
  let a := -12*A
  let b := -18*B
  let d := -36*B
  let e := 8*A^2
  have nz : a*e-b*d ≠ 0 := by
    dsimp only [a,b,d,e]
    rw [determinant]
    exact mul_ne_zero (by norm_num) h
  have cancel {v : V} (hv : (a*e-b*d) • v ∈ S) : v ∈ S := by
    have mem := S.smul_mem (a*e-b*d)⁻¹ hv
    rwa [← mul_smul, inv_mul_cancel₀ nz, one_smul] at mem
  constructor
  · apply cancel
    have mem := S.sub_mem (S.smul_mem e h₁) (S.smul_mem b h₂)
    change e • (a • x + b • c) - b • (d • x + e • c) ∈ S at mem
    rw [smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul,
      mul_comm e b, add_sub_add_right_eq_sub, mul_comm e a, ← sub_smul] at mem
    exact mem
  · apply cancel
    have mem := S.sub_mem (S.smul_mem a h₂) (S.smul_mem d h₁)
    change a • (d • x + e • c) - d • (a • x + b • c) ∈ S at mem
    rw [smul_add, smul_add, ← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul,
      mul_comm d a, add_sub_add_left_eq_sub, mul_comm d b, ← sub_smul] at mem
    exact mem
end Span

end EllipticTraces
