import CutOverlaps.PairSliceKernel

/-! A finite report that keeps the conditional probability in
one interval also keeps the report-conditioned average there. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.Slice
open Cells

variable {Ω Z : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace Z] {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → Z}
    (mY : Measurable Y)

include mY

theorem conditional_integral {U : Set Ω} (mU : MeasurableSet U) {T : Set Z}
    (mT : MeasurableSet T) :
    (∫ x in Y ⁻¹' T, (posterior μ Y (Y x)).real U ∂μ) = μ.real ((Y ⁻¹' T) ∩ U) := by
  simp only [measureReal_def]
  rw [integral_toReal (f := fun x => posterior μ Y (Y x) U) (((Kernel.measurable_coe (posterior μ Y) mU).comp mY).aemeasurable)
    (ae_of_all _ fun x => measure_lt_top (posterior μ Y (Y x)) U),posterior,
    setLIntegral_preimage_condDistrib mY measurable_id.aemeasurable mU mT]
  rfl

theorem conditional_close (G : Cells Ω) (R : Cells Z) {x : Ω} {δ : ℝ}
    (pos : 0 < μ.real ((R.read mY).atPoint x))
    (close : ∀ z ∈ R.atPoint (Y x),
      |(posterior μ Y z).real (G.atPoint x) - (posterior μ Y (Y x)).real (G.atPoint x)| ≤ δ) :
    |chance μ G (R.read mY) x - (posterior μ Y (Y x)).real (G.atPoint x)| ≤ δ := by
  let c := (posterior μ Y (Y x)).real (G.atPoint x)
  let B := Y ⁻¹' R.atPoint (Y x)
  let f := fun y => (posterior μ Y (Y y)).real (G.atPoint x)
  have it : Integrable f μ := integrable_toReal_condDistrib mY.aemeasurable (G.meas x)
  have h := norm_setIntegral_le_of_norm_le_const (μ := μ) (f := fun y => f y - c)
    (C := δ) (measure_lt_top μ B) (fun y hy => by
      rw [Real.norm_eq_abs]
      exact close _ hy)
  have e : (∫ y in B, f y ∂μ) = μ.real (B ∩ G.atPoint x) :=
    conditional_integral mY (G.meas x) (R.meas _)
  rw [integral_sub it.integrableOn (integrable_const _),e,setIntegral_const,
    smul_eq_mul,Real.norm_eq_abs] at h
  change 0 < μ.real B at pos
  change |μ.real (B ∩ G.atPoint x) / μ.real B - c| ≤ δ
  rwa [div_sub' pos.ne',abs_div,abs_of_pos pos,div_le_iff₀ pos]


end CutOverlaps.Slice
