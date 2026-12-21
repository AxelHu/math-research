import CircleLists.Ordered.Restrict

/-! Finite-dimensional positivity on every pin tuple even for a non-discrete ambient pin space. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W C Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure W)
variable (f : Z → W → ℂ) (D : Ω → List (Mask Z W C))

variable {I : Type*} (v : I → Z)

def pull (ω : Ω) := (D ω).map (restrictMask v)

omit [IsProbabilityMeasure μ] in
theorem sampled_actual :
    actual μ ν (f ∘ v) (pull D v) = (actual μ ν f D).submatrix v v := by
  ext i j
  simp only [Matrix.submatrix_apply,actual_apply,symbol,pull,restrict_full,Function.comp_apply]

omit [IsProbabilityMeasure μ] in
theorem sampled_upper :
    upper μ ν (f ∘ v) (pull D v) = (upper μ ν f D).submatrix v v := by
  ext i j
  simp only [Matrix.submatrix_apply,upper_apply,pairSymbol,pull,restrict_surviving,Function.comp_apply]

theorem sampled_order [Fintype I] (h : Admissible D) (hf : ∀ z, MemLp (f z) 2 ν) :
    (actual μ ν f D).submatrix v v ≤ (upper μ ν f D).submatrix v v := by
  rw [←sampled_actual,←sampled_upper]
  exact ordered_tt μ ν (f ∘ v) (pull D v) (restrict_admissible v h) (fun i => hf (v i))

end Average

end CircleLists.Ordered
