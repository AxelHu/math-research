import CircleLists.Ordered.SampledOrder
import Mathlib.Probability.Independence.Basic

/-! Sampling a pair of coordinates. Treat the diagonal with its own distribution. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

open ProbabilityTheory

variable {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) [IsProbabilityMeasure ρ]
variable {I : Type*} [Fintype I]

abbrev samples (I : Type*) [Fintype I] := Measure.pi (fun _ : I => ρ)

theorem eval_pin (i : I) : MeasurePreserving (fun v : I → Z => v i) (samples ρ I) ρ :=
  measurePreserving_eval (fun _ : I => ρ) i

theorem eval_pair {i j : I} (hij : i ≠ j) :
    MeasurePreserving (fun v : I → Z => (v i,v j)) (samples ρ I) (ρ.prod ρ) := by
  have h : iIndepFun (fun i : I => fun v : I → Z => v i) (samples ρ I) :=
    iIndepFun_pi (μ:=fun _ : I => ρ) (X:=fun _ => id) (fun _ => aemeasurable_id)
  have hi := eval_pin ρ i
  have hj := eval_pin ρ j
  have h' := (indepFun_iff_map_prod_eq_prod_map_map hi.measurable.aemeasurable
    hj.measurable.aemeasurable).mp (h.indepFun hij)
  rw [hi.map_eq,hj.map_eq] at h'
  exact ⟨hi.measurable.prodMk hj.measurable,h'⟩

omit [Fintype I] [IsProbabilityMeasure ρ] in
theorem integral_preserved {Y : Type*} [MeasurableSpace Y] {γ : Measure Y}
    {u : Z → Y} (hu : MeasurePreserving u ρ γ) {g : Y → ℝ} (hg : Integrable g γ) :
    ∫ v, g (u v) ∂ρ = ∫ y, g y ∂γ := by
  have hm : AEStronglyMeasurable g (ρ.map u) := hu.map_eq.symm ▸ hg.aestronglyMeasurable
  exact (integral_map hu.measurable.aemeasurable hm).symm.trans (by rw [hu.map_eq])

end Average

end CircleLists.Ordered
