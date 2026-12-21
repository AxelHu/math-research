import CutOverlaps.TwoEnds
import MobiusOverlaps.ManyCuts
import Mathlib.Probability.ConditionalProbability

/-! Admissible futures obtained from a bounded number of actual
independent cuts. One may condition the cut sample on any event
of uniformly positive mass before reading the future. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A ι : Type*} [MeasurableSpace A] (p : Process A)
    (b : ι → ℕ → ℤ) (k : ℕ)

def cutFuture (j : ι) := (p.reference (b j) k).map future

instance cutFuture_probability (j : ι) : IsProbabilityMeasure (cutFuture p b k j) :=
  Measure.isProbabilityMeasure_map measurable_future.aemeasurable

theorem cutFuture_ac : FamilyAC (base p) (cutFuture p b k) := by
  have a := (p.many_cuts b k).map (fun _ => measurable_future (A := A))
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := a.small hε
  exact ⟨δ,hδ,fun j E hE low => (h j E hE low).le⟩

variable (R : ι → Set (Path A)) {c : ℝ}

def selected (j : ι) := (ProbabilityTheory.cond (p.reference (b j) k) (R j)).map future

theorem selected_probability (hc : 0 < c)
    (mass : ∀ j, c ≤ (p.reference (b j) k).real (R j)) (j : ι) :
    IsProbabilityMeasure (selected p b k R j) := by
  have nz : p.reference (b j) k (R j) ≠ 0 := by
    intro h
    exact (hc.trans_le (mass j)).ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr h)
  letI := cond_isProbabilityMeasure nz
  exact Measure.isProbabilityMeasure_map measurable_future.aemeasurable

theorem selected_ac (hc : 0 < c) (hm : ∀ j, MeasurableSet (R j))
    (mass : ∀ j, c ≤ (p.reference (b j) k).real (R j)) :
    FamilyAC (base p) (selected p b k R) := by
  intro ε hε
  obtain ⟨δ,hδ,low⟩ := cutFuture_ac p b k _ (mul_pos hε hc)
  refine ⟨δ,hδ,fun j E hE sm => ?_⟩
  let μ := p.reference (b j) k
  have e : (selected p b k R j).real E * μ.real (R j) =
      μ.real (R j ∩ (future ⁻¹' E)) := by
    rw [selected,measureReal_def,Measure.map_apply measurable_future hE,
      measureReal_def,←ENNReal.toReal_mul,measureReal_def]
    exact congrArg ENNReal.toReal (cond_mul_eq_inter (hm j) _ μ)
  have a : μ.real (future ⁻¹' E) ≤ ε*c := by
    have d := low j E hE sm
    rwa [cutFuture,measureReal_def,Measure.map_apply measurable_future hE] at d
  apply le_of_mul_le_mul_right _ hc
  calc
    _ ≤ (selected p b k R j).real E * μ.real (R j) :=
      mul_le_mul_of_nonneg_left (mass j) measureReal_nonneg
    _ = _ := e
    _ ≤ _ := (measureReal_mono inter_subset_right).trans a

variable [MeasurableSingletonClass A] [Countable A]

theorem selected_ends (hc : 0 < c) (hm : ∀ j, MeasurableSet (R j))
    (mass : ∀ j, c ≤ (p.reference (b j) k).real (R j))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    Nonempty (Ends p (selected p b k R) ε η) := by
  letI : ∀ j, IsProbabilityMeasure (selected p b k R j) :=
    selected_probability p b k R hc mass
  exact two_ends (selected_ac p b k R hc hm mass) hε hη

end CutOverlaps
