import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-! Real orthogonal actions in dimensions one and two.
The classification starts from genuine real linear isometries. -/

noncomputable section
open scoped ComplexConjugate RealInnerProductSpace
namespace MobiusOverlaps.Small

abbrev Plane := ℂ ≃ₗᵢ[ℝ] ℂ
abbrev Line := ℝ ≃ₗᵢ[ℝ] ℝ

def conjugate (b : Bool) (z : ℂ) : ℂ := if b then conj z else z

theorem line (f : Line) : ∃ b : Bool, ∀ x : ℝ, f x = if b then -x else x := by
  have h : |f 1| = 1 := by rw [←Real.norm_eq_abs, f.norm_map, norm_one]
  have e (x : ℝ) : f x = x * f 1 := by simpa using f.map_smul x (1:ℝ)
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with hp|hn
  · exact ⟨false, fun x => by rw [e,hp]; simp⟩
  · exact ⟨true, fun x => by rw [e,hn]; simp⟩

theorem plane (f : Plane) : ∃ b : Bool, ∀ z : ℂ, f z = f 1 * conjugate b z := by
  have u : ‖f 1‖ = 1 := by simp
  have c : f 1 * conj (f 1) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq,u]
    norm_num
  let v := conj (f 1) * f Complex.I
  have vc : f Complex.I = f 1 * v := by
    dsimp [v]
    rw [←mul_assoc,c,one_mul]
  have vn : ‖v‖ = 1 := by simp [v]
  have h : ‖1+v‖^2 = 2 := by
    have e : f (1 + Complex.I) = f 1 * (1+v) := by rw [map_add,vc,mul_add,mul_one]
    have h' := f.norm_map (1 + Complex.I)
    rw [e, norm_mul,u,one_mul] at h'
    rw [h',Complex.sq_norm,Complex.normSq_apply]
    norm_num
  have t := congrArg (fun x : ℝ => x^2) vn
  change ‖v‖^2 = 1^2 at t
  rw [Complex.sq_norm,Complex.normSq_apply] at h t
  simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,zero_add] at h
  have vre : v.re = 0 := by linarith
  rw [vre] at t
  have vim : v.im = 1 ∨ v.im = -1 := by
    have : (v.im - 1)*(v.im + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with p|p
    · left; linarith
    · right; linarith
  have action (z : ℂ) : f z = z.re * f 1 + z.im * f Complex.I := by
    have dz : z = z.re • (1:ℂ) + z.im • Complex.I := by
      rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
    calc
      f z = f (z.re • (1:ℂ) + z.im • Complex.I) := congrArg _ dz
      _ = _ := by rw [map_add,map_smul,map_smul,Complex.real_smul,Complex.real_smul]
  rcases vim with vi|vi
  · refine ⟨false, fun z => ?_⟩
    have eq : v = Complex.I := Complex.ext vre vi
    rw [action,vc,eq]
    change _ = f 1 * z
    nth_rw 3 [←Complex.re_add_im z]
    ring
  · refine ⟨true, fun z => ?_⟩
    have eq : v = -Complex.I := Complex.ext (by simp [vre]) (by simp [vi])
    rw [action,vc,eq]
    change _ = f 1 * conj z
    have idz := congrArg (conj : ℂ → ℂ) (Complex.re_add_im z)
    simp only [map_add,map_mul,Complex.conj_ofReal,Complex.conj_I] at idz
    rw [←idz]
    ring

end MobiusOverlaps.Small
