import CutOverlaps.PacketGainStageEntropy

/-! Exact entropy of two independent finite records, then the
lower bound that allows conditioning on any gate label. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Dictionary

namespace Stage
variable {Y Γ : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (ρ : Measure Y) [IsProbabilityMeasure ρ] (γ : Measure Γ) [IsProbabilityMeasure γ]

theorem independent_price :
    Dictionary.price (ρ.prod γ) id = Dictionary.price ρ id + Dictionary.price γ id := by
  let μ := ρ.prod γ
  let U := (label (id : Y → Y)).read (show Measurable (@Prod.fst Y Γ) from measurable_fst)
  let V := (label (id : Γ → Γ)).read (show Measurable (@Prod.snd Y Γ) from measurable_snd)
  have left : entropy μ univ U (blank _) = Dictionary.price ρ id := by
    have e := read_entropy measurable_fst μ (label id) (blank _)
    have eq : μ.map Prod.fst = ρ := Measure.fst_prod
    rw [eq] at e
    exact e
  have right : entropy μ univ V (blank _) = Dictionary.price γ id := by
    have e := read_entropy measurable_snd μ (label id) (blank _)
    have eq : μ.map Prod.snd = γ := Measure.snd_prod
    rw [eq] at e
    exact e
  have mp : MeasurePreserving id μ (ρ.prod γ) := ⟨measurable_id,Measure.map_id⟩
  have free : Separate μ U V := independent_reads mp (label id) (label id)
  have eq : label (id : Y × Γ → Y × Γ) = U.pair V := by
    apply Cells.ext
    intro z
    ext w
    change w = z ↔ w.1 = z.1 ∧ w.2 = z.2
    exact Prod.ext_iff
  rw [← left,← right,Dictionary.price,eq]
  exact paid_label μ (show U.refines U from fun _ => Subset.rfl) free

theorem conditional_le {X : Type*} (idx : Γ → X) :
    entropy γ univ (label id) (label idx) ≤ Dictionary.price γ id :=
  entropy_mono γ MeasurableSet.univ _ (show (label idx).refines (blank Γ) from
    fun _ => by rw [blank_at]; exact subset_univ _)

end Stage
end DistinctPressure.PacketGain
