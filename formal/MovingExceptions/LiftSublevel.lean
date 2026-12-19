import MovingExceptions.CylinderSublevel

/-! Pull a sublevel estimate back to addresses. Cylinders can then
be disjoint on the domain even if their images overlap, and there
is no measurability condition on the choice of the testing frame. -/
noncomputable section
namespace MovingExceptions.Strips
open MeasureTheory Set
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {ξ : Measure Ω} [IsFiniteMeasure ξ] {μ : Measure X} {f : Ω → X}
    {U : Set Ω} {V : Set X} {g : X → ℝ} {A τ : ℝ}

theorem Sublevel.pull (h : Sublevel μ V g A τ) (hf : AEMeasurable f ξ)
    (he : ξ.map f = μ) (hm : MapsTo f U V) :
    Sublevel ξ U (fun z => g (f z)) A τ := by
  subst μ
  intro u hu hu'
  have hle : {z | z ∈ U ∧ g (f z) ≤ u} ⊆ f ⁻¹' {x | x ∈ V ∧ g x ≤ u} :=
    fun _ hz => ⟨hm hz.1,hz.2⟩
  refine le_trans ?_ (h u hu hu')
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    ((measure_mono hle).trans (Measure.le_map_apply hf _))

end MovingExceptions.Strips
