import CircleLists.Ordered.Pairing

/-! Actual forward and adjoint pairing and the ordered TT* comparison on arbitrary pins. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
variable {ρ : Measure Z} {ν : Measure W} {u : Z → W → ℂ} {g : W → ℝ} {x : Z → ℂ}

theorem forward_lp [SFinite ν] [IsFiniteMeasure ρ]
    (hu : Majorized ν u g) {b : W → ℂ} (hb : MemLp b 2 ν) :
    MemLp (forward ν u b) 2 ρ := by
  have ha : AEStronglyMeasurable (fun p : Z × W => b p.2) (ρ.prod ν) :=
    hb.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hm : AEStronglyMeasurable (forward ν u b) ρ :=
    (hu.joint.aestronglyMeasurable.mul ha).integral_prod_right'
  have hi : Integrable (fun w => ‖g w‖ * ‖b w‖) ν := hu.envelope.norm.integrable_mul hb.norm
  apply MemLp.of_bound hm (∫ w, ‖g w‖ * ‖b w‖ ∂ν)
  refine ae_of_all _ (fun z => norm_integral_le_of_norm_le hi (ae_of_all _ fun w => ?_))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hu.bound _ _) (norm_nonneg _)

section Pins

variable {C Ω : Type*} [MeasurableSpace Ω] [IsProbabilityMeasure ρ] [SFinite ν]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {f : Z → W → ℂ} {D : Ω → List (Mask Z W C)}

def dual (ρ : Measure Z) (f : Z → W → ℂ) (D : Ω → List (Mask Z W C))
    (x : Z → ℂ) (w : W) := ∫ z, conj (f z w * symbol μ D z w) * x z ∂ρ

theorem pin_comparison (h : Joint D) (hf : Majorized ν f g) (hx : MemLp x 2 ρ)
    {b : W → ℂ} (hb : MemLp b 2 ν) :
    MemLp (transform μ ν f D b) 2 ρ ∧
    MemLp (dual μ ρ f D x) 2 ν ∧
    (∫ z, conj (x z) * transform μ ν f D b z ∂ρ) =
      (∫ w, conj (dual μ ρ f D x w) * b w ∂ν) ∧
    (∫ w, ‖dual μ ρ f D x w‖^2 ∂ν) ≤ energy ρ (upper μ ν f D) x := by
  have ha := ordered_adjoint μ h hf hx
  have hu := masked_rows μ h hf
  exact ⟨forward_lp hu hb,ha.1,pairing hu (hx.integrable (by norm_num)) hb,ha.2⟩

end Pins

end Average

end CircleLists.Ordered
