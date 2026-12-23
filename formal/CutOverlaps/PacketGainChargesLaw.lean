import CutOverlaps.PacketGainChargesSource
import CutOverlaps.PacketGainRowFree
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Drawing one target with the prescribed pressure weights.
The auxiliary law may be arbitrary. All equalities are for the
unnormalized fibers of the actual product law. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect Angles Line

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {p : ℕ → α → ℝ}


open scoped ENNReal

variable {n : ℕ} {w : α → ℝ}

def targetPMF (h : S.Target n w) : PMF (Scale.Support S n) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (Scale.law S n w x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (Scale.law_positive h i).le),
      Scale.law_total h, ENNReal.ofReal_one])

def targetLaw [MeasurableSpace (Scale.Support S n)] (h : S.Target n w) :
    Measure (Scale.Support S n) := (targetPMF h).toMeasure

instance target_probability [MeasurableSpace (Scale.Support S n)] (h : S.Target n w) :
    IsProbabilityMeasure (targetLaw h) := by
  unfold targetLaw
  infer_instance

theorem target_weight [MeasurableSpace (Scale.Support S n)]
    [MeasurableSingletonClass (Scale.Support S n)] (h : S.Target n w)
    (x : Scale.Support S n) :
    (targetLaw h).real {x} = Scale.law S n w x := by
  rw [measureReal_def,targetLaw,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (Scale.law_positive h x).le

variable {Y X I : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y] [Fintype Y] [Fintype X]
    (ν : Measure Y) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

omit [MeasurableSingletonClass Y] [Fintype X] [Fintype Y] in
theorem target_draw {p : X → ℝ} (atoms : ∀ x, μ.real {x} = p x) (x : X) :
    (ν.prod μ).real (Prod.snd ⁻¹' {x}) = p x := by
  have mp : MeasurePreserving Prod.snd (ν.prod μ) μ := ⟨measurable_snd,Measure.snd_prod⟩
  exact (mp.measureReal_preimage (measurableSet_singleton x).nullMeasurableSet).trans (atoms x)

omit [MeasurableSingletonClass X] [IsProbabilityMeasure ν] in
theorem sample_factors (g : Y → I) {p : X → ℝ} (atoms : ∀ x, μ.real {x} = p x) :
    Factors (ν.prod μ) (g ∘ Prod.fst) Prod.snd
      (fun i => (ν.prod μ).real ((g ∘ Prod.fst) ⁻¹' {i})) p := by
  intro i x
  have mp : MeasurePreserving Prod.fst (ν.prod μ) ν := ⟨measurable_fst,Measure.fst_prod⟩
  change (ν.prod μ).real ((g ⁻¹' {i}) ×ˢ ({x} : Set X)) =
    (ν.prod μ).real (Prod.fst ⁻¹' (g ⁻¹' {i})) * p x
  rw [measureReal_prod_prod,mp.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet,
    atoms]

end DistinctPressure.PacketGain
