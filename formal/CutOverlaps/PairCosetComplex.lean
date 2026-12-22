import CutOverlaps.PairCosetPrice
import Mathlib.Analysis.Complex.Isometry

/-! One bit records orientation. A reversal conjugates each later
rotation, so the angle increments still have a commutative product. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells

open Complex ComplexConjugate

namespace PlaneRotation
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] ℂ)

def sign (i : Bool) : Module.End ℝ ℂ :=
  if i then conjLIE.toLinearEquiv.toLinearMap else LinearMap.id

def eval (z : ℂ) (i : Bool) : Module.End ℝ E :=
  e.symm.toLinearEquiv.toLinearMap.comp
    ((LinearMap.mul ℝ ℂ z).comp ((sign i).comp e.toLinearEquiv.toLinearMap))

theorem act (z : ℂ) (i : Bool) (x : E) :
    e (eval e z i x) = z * sign i (e x) :=
  e.apply_symm_apply _

theorem update (z w : ℂ) (i j : Bool) :
    eval e z i * eval e w j = eval e (z * sign i w) (i ^^ j) := by
  apply LinearMap.ext
  intro x
  apply e.injective
  change e (eval e z i (eval e w j x)) = _
  rw [act,act,act]
  cases i <;> cases j <;> simp [sign,mul_assoc]

variable [FiniteDimensional ℝ E]

theorem classify (U : Module.End ℝ E) (norm : ∀ x, ‖U x‖ = ‖x‖) :
    ∃ z i, U = eval e z i := by
  let u : E →ₗᵢ[ℝ] E := ⟨U,norm⟩
  let g := e.symm.trans ((u.toLinearIsometryEquiv rfl).trans e)
  obtain ⟨z,h|h⟩ := linear_isometry_complex g
  · refine ⟨z.val,false,?_⟩
    apply LinearMap.ext
    intro x
    apply e.injective
    have eq : e (U x) = g (e x) := by
      change e (U x) = e (U (e.symm (e x)))
      rw [e.symm_apply_apply]
    rw [eq,h,rotation_apply,act]
    rfl
  refine ⟨z.val,true,?_⟩
  apply LinearMap.ext
  intro x
  apply e.injective
  have eq : e (U x) = g (e x) := by
    change e (U x) = e (U (e.symm (e x)))
    rw [e.symm_apply_apply]
  rw [eq,h,LinearIsometryEquiv.trans_apply,rotation_apply,act]
  rfl

def steps (U : A → Module.End ℝ E) (norm : ∀ a x, ‖U a x‖ = ‖x‖) :
    CommutingSteps U Bool ℂ := by
  choose z i hi using fun a => classify e (U a) (norm a)
  refine ⟨false,fun j a => j ^^ i a,fun k => sign k.1 (z k.2),eval e,?_,?_⟩
  · apply LinearMap.ext
    intro x
    apply e.injective
    rw [act,one_mul]
    rfl
  intro u j a
  rw [hi a,update]

end PlaneRotation

end CutOverlaps.Dictionary.MetricCode
