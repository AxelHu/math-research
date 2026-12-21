import CircleLists.Ordered.ForwardBound

/-! Complete masked integral input bound with actual local list data. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W C Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure W)
variable (f : Z → W → ℂ) (D : Ω → List (Mask Z W C))

def transform (b : W → ℂ) := applyRows ν (column μ f D) b

omit [IsProbabilityMeasure μ] in
theorem transform_apply (b : W → ℂ) (z : Z) :
    transform μ ν f D b z = ∫ w, f z w * symbol μ D z w * b w ∂ν := rfl


variable [Fintype Z] [DecidableEq Z] {I J : Type*} [Fintype I] [Fintype J]
variable {F : I → Matrix Z Z ℂ} {E : J → Matrix Z Z ℂ} {L H B r : ℝ}
variable (h : Admissible D) (hf : ∀ z, MemLp (f z) 2 ν)
variable (A : Lists (upper μ ν f D) F E L H B)
include h hf A

theorem small (hL : 0 < L) (hr : 0 < r) (hM : 0 ≤ H+B)
    {b : W → ℂ} (hb : MemLp b 2 ν) :
    ‖(EuclideanSpace.equiv Z ℂ).symm (damp r F *ᵥ transform μ ν f D b)‖^2 ≤
      (H+B+r*(Real.sqrt L/2)) * ∫ w, ‖b w‖^2 ∂ν :=
  forward_bound (column_lp μ h hf) hb (by positivity)
    (compressed_le_one μ ν f D h hf A hL hr hM)

end Average

end CircleLists.Ordered
