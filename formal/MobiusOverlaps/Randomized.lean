import MobiusOverlaps.Comparison

/-! Postprocessing by a common Markov kernel, and adjoining an
independent sample. Neither operation changes the constants. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace MobiusOverlaps.Cuts

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {P Q : Measure X} {D η : ℝ}

theorem unit_integral (ν : Measure Y) [IsProbabilityMeasure ν]
    {f : Y → ℝ≥0∞} (hf : ∀ y, f y ≤ 1) : (∫⁻ y, f y ∂ν) ≤ 1 := by
  refine (lintegral_mono (g := fun _ => 1) hf).trans_eq ?_
  simp

theorem Controls.kernel (h : Controls P Q D η) (κ : Kernel X Y) [IsMarkovKernel κ] :
    Controls (P.bind κ) (Q.bind κ) D η := by
  intro f hf one
  rw [Measure.lintegral_bind κ.aemeasurable hf.aemeasurable,
    Measure.lintegral_bind κ.aemeasurable hf.aemeasurable]
  exact h _ (hf.lintegral_kernel (κ := κ)) (fun x => unit_integral (κ x) one)

theorem Controls.independent (h : Controls P Q D η) (ν : Measure Y)
    [IsProbabilityMeasure ν] : Controls (P.prod ν) (Q.prod ν) D η := by
  intro f hf one
  rw [lintegral_prod _ hf.aemeasurable,lintegral_prod _ hf.aemeasurable]
  exact h _ (Measurable.lintegral_prod_right (f := fun x y => f (x,y)) hf)
    (fun x => unit_integral ν (fun y => one (x,y)))

theorem markov_probability [IsProbabilityMeasure P] (κ : Kernel X Y) [IsMarkovKernel κ] :
    IsProbabilityMeasure (P.bind κ) := by
  refine ⟨?_⟩
  rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
  simp

end MobiusOverlaps.Cuts
