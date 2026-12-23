import CutOverlaps.PlaceSelectActionLift

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

variable {M : Mat} {x : ℂ}

def factor (M : Mat) (x : ℂ) : ℂ := (den M x ^ 2)⁻¹

theorem eigen_trace (one : M.det = 1) (fix : Sends M x x) :
    den M x + (den M x)⁻¹ = M.trace := by
  have e := eig_iff.mpr ⟨ray x,ray_ne x,fix.eigen⟩
  have n := (sends_iff.mp fix).1
  rw [one] at e
  apply mul_right_cancel₀ n
  rw [add_mul,inv_mul_cancel₀ n]
  linear_combination e

theorem trace_formula (one : M.det = 1) (fix : Sends M x x) :
    M.trace^2 = (factor M x)⁻¹ + 2 + factor M x := by
  have n := (sends_iff.mp fix).1
  rw [← eigen_trace one fix,factor,inv_inv]
  field_simp
  ring

theorem factor_im (one : M.det = 1) (fix : Sends M x x)
    (nr : (M.trace^2).im ≠ 0) : (factor M x).im ≠ 0 := by
  intro h
  apply nr
  rw [trace_formula one fix]
  simp [Complex.inv_im,h]

structure Pole (M : Mat) (x : ℂ) where
  U : Mat
  u : U.det ≠ 0
  a : ℂ
  b : ℂ
  strong : ‖b‖ < ‖a‖
  diagonal : U⁻¹*M*U = diag2 a b
  first : U.col 0 = ray x
  slope : b/a = factor M x

theorem pole (one : M.det = 1) (fix : Sends M x x) (lt : ‖factor M x‖ < 1) :
    Nonempty (Pole M x) := by
  let a := den M x
  have n : a ≠ 0 := (sends_iff.mp fix).1
  have pa := norm_pos_iff.mpr n
  have ratio : a⁻¹ / a = factor M x := by
    unfold factor a
    rw [div_eq_mul_inv,←sq,inv_pow]
  rw [←ratio,norm_div,div_lt_one pa] at lt
  have ne : a ≠ a⁻¹ := fun e => lt.ne (congrArg norm e.symm)
  have y : (a⁻¹)^2 - M.trace*a⁻¹ + M.det = 0 := by
    rw [← eigen_trace one fix,one]
    change (a⁻¹)^2 - (a + a⁻¹)*a⁻¹ + 1 = 0
    rw [add_mul,mul_inv_cancel₀ n]
    ring
  obtain ⟨v,hv,e⟩ := eig_iff.mp y
  let U := pair (ray x) v
  have p : U.det ≠ 0 := by
    intro bad
    obtain ⟨c,t⟩ := proportional (ray_ne x) bad
    have h : M.mulVec v = a • v := by
      rw [t,mulVec_smul,fix.eigen,smul_comm]
    exact ne ((smul_left_injective ℂ hv) (h.symm.trans e))
  refine ⟨U,p,a,a⁻¹,lt,?_,rfl,ratio⟩
  rw [mul_assoc,show M*U = U * diag2 a a⁻¹ from diagonalize fix.eigen e,adj_assoc p]

end Projective

end CutOverlaps.PlaceSelect
