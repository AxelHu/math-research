import CutOverlaps.PacketGainFreshLaw
import CutOverlaps.HistoryStageDraw

/-! Reveal the target, exactly the first two marker tickets, the
clock, the transverse cut and the stopped prefix. The third ticket
remains independent of all of these and of the gate. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


namespace Stage


variable {C Y Γ U V : Type} {s : ℕ} [NeZero s]
    [MeasurableSpace C] [MeasurableSingletonClass C] [Finite C]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Finite Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Finite Γ]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Finite U]
    [MeasurableSpace V] [MeasurableSingletonClass V] [Finite V]

def recut (s : ℕ) : ((Tickets s × C × Y × Γ) × V) × U ≃
    (U × Fin s × Fin s × C × Y) × Γ × Fin s × V where
  toFun := fun ⟨⟨⟨⟨a,b,c⟩,x,y,g⟩,v⟩,u⟩ => ((u,a,b,x,y),g,c,v)
  invFun := fun ⟨⟨u,a,b,x,y⟩,g,c,v⟩ => ((((a,b,c),x,y,g),v),u)
  left_inv _ := rfl
  right_inv _ := rfl

theorem recut_law (s : ℕ) [NeZero s]
    (τ : Measure C) [IsProbabilityMeasure τ] (ρ : Measure Y) [IsProbabilityMeasure ρ]
    (γ : Measure Γ) [IsProbabilityMeasure γ] (μ : Measure U) [IsProbabilityMeasure μ]
    (η : Measure V) [IsProbabilityMeasure η] :
    MeasurePreserving (recut s)
      ((((ticket s).prod (τ.prod (ρ.prod γ))).prod η).prod μ)
      ((μ.prod ((coin s).prod ((coin s).prod (τ.prod ρ)))).prod (γ.prod ((coin s).prod η))) := by
  refine ⟨measurable_of_finite _,Measure.ext_of_singleton fun z => ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have pre : (recut s : ((Tickets s × C × Y × Γ) × V) × U → _) ⁻¹' {z} =
      {(recut s).symm z} := by
    ext x
    exact (recut s).apply_eq_iff_eq_symm_apply
  rw [pre]
  rcases z with ⟨⟨u,a,b,x,y⟩,g,c,v⟩
  simp only [recut,Equiv.coe_fn_symm_mk,ticket,← Set.singleton_prod_singleton,Measure.prod_prod]
  ac_rfl

end Stage
end DistinctPressure.PacketGain
