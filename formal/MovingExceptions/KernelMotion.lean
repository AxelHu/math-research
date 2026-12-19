import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! A formula in a fixed ambient space for the orthogonal projection
onto a moving kernel. Analyticity only needs surjectivity at the
point where the power series is taken. -/
noncomputable section
namespace MovingExceptions.Motion
open Function ContinuousLinearMap

section Calculus
variable {W X Y Z : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {w : W}

theorem analytic_comp {A : W → Y →L[ℝ] Z} {B : W → X →L[ℝ] Y}
    (hA : AnalyticAt ℝ A w) (hB : AnalyticAt ℝ B w) :
    AnalyticAt ℝ (fun t => (A t).comp (B t)) w :=
  ((compL ℝ X Y Z).analyticAt_bilinear _).comp₂ hA hB

theorem analytic_eval {A : W → X →L[ℝ] Y} {v : W → X}
    (hA : AnalyticAt ℝ A w) (hv : AnalyticAt ℝ v w) :
    AnalyticAt ℝ (fun t => A t (v t)) w :=
  ((ContinuousLinearMap.apply ℝ Y).analyticAt_bilinear _).comp₂ hv hA

end Calculus

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

def project (A : X →L[ℝ] Y) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - A.adjoint.comp ((Ring.inverse (A.comp A.adjoint)).comp A)

theorem fixed (A : X →L[ℝ] Y) {v : X} (hv : A v = 0) : project A v = v := by
  simp [project,hv]

variable [FiniteDimensional ℝ Y]

theorem gram_unit {A : X →L[ℝ] Y} (h : Surjective A) : IsUnit (A.comp A.adjoint) := by
  have hinj : Injective (A.comp A.adjoint) := by
    intro u v huv
    have he : A (A.adjoint (u-v)) = 0 := by
      rw [map_sub,map_sub,sub_eq_zero]
      exact huv
    have hz : A.adjoint (u-v) = 0 :=
      (inner_self_eq_zero (𝕜:=ℝ)).mp (by rw [adjoint_inner_left,he,inner_zero_right])
    obtain ⟨x,hx⟩ := h (u-v)
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜:=ℝ)).mp
    calc
      _ = inner ℝ (u-v) (A x) := by rw [hx]
      _ = 0 := by rw [← adjoint_inner_left,hz,inner_zero_left]
  exact isUnit_iff_bijective.mpr ⟨hinj,
    (LinearMap.injective_iff_surjective (f:=(A.comp A.adjoint).toLinearMap)).mp hinj⟩

theorem in_kernel {A : X →L[ℝ] Y} (h : Surjective A) (x : X) : A (project A x) = 0 := by
  simp only [project,sub_apply,id_apply,map_sub,sub_eq_zero]
  exact (congrArg (fun T : Y →L[ℝ] Y => T (A x))
    (Ring.mul_inverse_cancel (A.comp A.adjoint) (gram_unit h))).symm

theorem contract {A : X →L[ℝ] Y} (h : Surjective A) (x : X) : ‖project A x‖ ≤ ‖x‖ := by
  let y := Ring.inverse (A.comp A.adjoint) (A x)
  have e : project A x + A.adjoint y = x := sub_add_cancel _ _
  have o : inner ℝ (project A x) (A.adjoint y) = 0 := by
    rw [adjoint_inner_right,in_kernel h,inner_zero_left]
  have t := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ o
  rw [e] at t
  nlinarith [norm_nonneg x, sq_nonneg ‖A.adjoint y‖]

theorem analytic_project {A : X →L[ℝ] Y} (h : Surjective A) :
    AnalyticAt ℝ (project (X:=X) (Y:=Y)) A := by
  have hadj : AnalyticAt ℝ (fun T : X →L[ℝ] Y => T.adjoint) A := by
    let L : (X →L[ℝ] Y) →L[ℝ] Y →L[ℝ] X :=
      (adjoint (𝕜:=ℝ) (E:=X) (F:=Y)).toContinuousLinearEquiv.toContinuousLinearMap
    exact L.analyticAt _
  have hid : AnalyticAt ℝ (fun T : X →L[ℝ] Y => T) A := analyticAt_id
  have hi : AnalyticAt ℝ (fun T : X →L[ℝ] Y => Ring.inverse (T.comp T.adjoint)) A :=
    (analyticOnNhd_inverse (𝕜:=ℝ) _ (gram_unit h)).comp (f:=fun T : X →L[ℝ] Y => T.comp T.adjoint)
      (analytic_comp hid hadj)
  exact analyticAt_const.sub (analytic_comp hadj (analytic_comp hi hid))

end MovingExceptions.Motion
