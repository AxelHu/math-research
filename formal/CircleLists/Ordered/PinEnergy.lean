import CircleLists.Ordered.GramIntegral

/-! The ordered diagonal-square comparison on an arbitrary probability of pins, including atoms. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W C Ω : Type*}
variable [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Ω]
variable {ν : Measure W} {f : Z → W → ℂ} {D : Ω → List (Mask Z W C)} {g : W → ℝ}
variable [SFinite ν] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {ρ : Measure Z} [IsProbabilityMeasure ρ] {x : Z → ℂ}

omit [SFinite ν] in
theorem masked_rows (h : Joint D) (hf : Majorized ν f g) :
    Majorized ν (fun z w => column μ f D w z) g :=
  ⟨h.column μ hf,hf.envelope,column_norm μ hf⟩

theorem pin_energy (h : Joint D) (hf : Majorized ν f g) (hx : MemLp x 2 ρ) :
    energy ρ (actual μ ν f D) x ≤ energy ρ (upper μ ν f D) x :=
  energy_mono (actual_bounded μ h hf) (upper_bounded μ h hf) hx
    (fun _ v => sampled_order μ ν f D v h.admissible hf.rows)

theorem ordered_adjoint (h : Joint D) (hf : Majorized ν f g) (hx : MemLp x 2 ρ) :
    MemLp (adjoint ρ (fun z w => column μ f D w z) x) 2 ν ∧
    (∫ w, ‖∫ z, conj (f z w * symbol μ D z w) * x z ∂ρ‖^2 ∂ν) ≤
      energy ρ (upper μ ν f D) x := by
  have hx' := hx.integrable (by norm_num)
  have hu := masked_rows μ h hf
  refine ⟨adjoint_lp hu hx',?_⟩
  exact (gramRows_energy hu hx').symm.le.trans (pin_energy μ h hf hx)

end Average

end CircleLists.Ordered
