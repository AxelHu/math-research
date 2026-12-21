import CircleLists.Ordered.IntegrableColumns

/-! The ordered TT* inequality for arbitrary directions and translations and finitely many pins. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W C Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure W)
variable (f : Z → W → ℂ) (D : Ω → List (Mask Z W C))

def actual := avg ν (fun w => square (column μ f D w))

def upper := avg ν (pairColumn μ f D)

omit [IsProbabilityMeasure μ] in
theorem actual_apply (z y : Z) :
    actual μ ν f D z y =
      ∫ w, (f z w * symbol μ D z w) * conj (f y w * symbol μ D y w) ∂ν := rfl

omit [IsProbabilityMeasure μ] in
theorem upper_apply (z y : Z) :
    upper μ ν f D z y =
      ∫ w, f z w * conj (f y w) * pairSymbol μ D z y w ∂ν := rfl

variable [Fintype Z] (h : Admissible D) (hf : ∀ z, MemLp (f z) 2 ν)
include h hf

theorem ordered_tt : actual μ ν f D ≤ upper μ ν f D :=
  avg_mono (lower_entries μ h hf) (upper_entries μ h hf) (column_le μ f h)

theorem actual_psd : (actual μ ν f D).PosSemidef :=
  avg_psd (lower_entries μ h hf) (fun _ => posSemidef_vecMulVec_self_star _)

theorem upper_psd : (upper μ ν f D).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp <|
    (actual_psd μ ν f D h hf).nonneg.trans (ordered_tt μ ν f D h hf)

end Average

end CircleLists.Ordered
