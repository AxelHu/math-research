import CutOverlaps.PacketGainFreshLaw

/-! A packet whose record splits into an exposed part, an
independent gate and an independent suffix. The suffix is
applied to the stationary continuation after conditioning. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain.Source
open Cells Angles Components Phase TestGeometry Line Probe

variable {K : Set unitInterval} (q : Source K) {k h l : ℕ}

variable {U B Γ : Type} [MeasurableSpace U] [MeasurableSpace B] [MeasurableSpace Γ]
    {μ : Measure U} {ρ : Measure B} [SFinite ρ] {γ : Measure Γ} [IsProbabilityMeasure γ]
    [IsProbabilityMeasure μ] {exposed : q.A → B} {gate : q.A → Γ} {laterPart : q.A → U}

theorem cut_joint
    (record : MeasurePreserving (fun a => (exposed a,gate a,laterPart a))
      q.ν (ρ.prod (γ.prod μ)))
    (suffix : U × unitInterval → unitInterval) (meas : Measurable suffix) :
    MeasurePreserving (fun w : Path q.A =>
      (exposed (w 0),gate (w 0),suffix (laterPart (w 0),q.seed (shift 1 w)))) q.paths
      (ρ.prod (γ.prod ((μ.prod q.seedLaw).map suffix))) := by
  have tail : MeasurePreserving suffix (μ.prod q.seedLaw) _ := ⟨meas,rfl⟩
  have first := (record.prod (MeasurePreserving.id q.seedLaw)).comp q.seed_joint
  have second := (measurePreserving_prodAssoc ρ (γ.prod μ) q.seedLaw).comp first
  have third := ((MeasurePreserving.id ρ).prod
    (measurePreserving_prodAssoc γ μ q.seedLaw)).comp second
  exact ((MeasurePreserving.id ρ).prod ((MeasurePreserving.id γ).prod tail)).comp third


variable [Finite B] [MeasurableSingletonClass B]

def cut_fresh
    (record : MeasurePreserving (fun a => (exposed a,gate a,laterPart a))
      q.ν (ρ.prod (γ.prod μ)))
    (suffix : U × unitInterval → unitInterval) (meas : Measurable suffix)
    (P : Cells (Path q.A))
    (read : ∀ x y : Path q.A, exposed (x 0) = exposed (y 0) → y ∈ P.atPoint x) :
    Fresh q.paths P γ ((μ.prod q.seedLaw).map suffix) := by
  letI : IsProbabilityMeasure ((μ.prod q.seedLaw).map suffix) :=
    Measure.isProbabilityMeasure_map meas.aemeasurable
  exact Fresh.from_joint P (fun x => exposed (x 0))
    (fun w => (gate (w 0),suffix (laterPart (w 0),q.seed (shift 1 w))))
    (q.cut_joint record suffix meas) read

end DistinctPressure.PacketGain.Source
