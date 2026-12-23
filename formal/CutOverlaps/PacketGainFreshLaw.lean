import CutOverlaps.PacketGainSampleSplit

/-! Independence survives conditioning by any finite label
determined by the exposed part, including null atoms. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Angles Components Phase TestGeometry

variable {Ω B Γ Y : Type} [MeasurableSpace Ω] [MeasurableSpace B]
    [MeasurableSpace Γ] [MeasurableSpace Y] [Finite B] [MeasurableSingletonClass B]
    {μ : Measure Ω} {ρ : Measure B} {γ : Measure Γ} {ν : Measure Y}
    [IsProbabilityMeasure γ] [IsProbabilityMeasure ν]


def Fresh.from_joint (P : Cells Ω) (exposed : Ω → B) (sample : Ω → Γ × Y)
    (joint : MeasurePreserving (fun x => (exposed x,sample x)) μ (ρ.prod (γ.prod ν)))
    (read : ∀ x y, exposed x = exposed y → y ∈ P.atPoint x) :
    Fresh μ P γ ν where
  sample := sample
  measurable := measurable_snd.comp joint.measurable
  law := by
    intro z E mE
    let B₀ := exposed '' P.atPoint z
    have mB : MeasurableSet B₀ := (Set.toFinite B₀).measurableSet
    have eq : exposed ⁻¹' B₀ = P.atPoint z := by
      apply Subset.antisymm _ (Set.subset_preimage_image _ _)
      rintro y ⟨x,hx,eq⟩
      rw [← P.stable hx]
      exact read x y eq
    have mp : MeasurePreserving exposed μ ρ :=
      (show MeasurePreserving Prod.fst (ρ.prod (γ.prod ν)) ρ from
        ⟨measurable_fst,Measure.fst_prod⟩).comp joint
    rw [← eq,mp.measureReal_preimage mB.nullMeasurableSet,inter_comm,mul_comm]
    change μ.real ((fun x => (exposed x,sample x)) ⁻¹' (B₀ ×ˢ E)) = _
    rw [joint.measureReal_preimage (mB.prod mE).nullMeasurableSet,measureReal_prod_prod]

end DistinctPressure.PacketGain.Probe
