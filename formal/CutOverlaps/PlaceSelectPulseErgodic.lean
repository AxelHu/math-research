import CutOverlaps.PlaceSelectPulseLaw

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
open Sim Tail Module DistinctPressure.Pressure.Covers
variable {B : Type*} [NeZero n] {V : Submodule ℝ ℂ} {q : Frame A}
namespace Pulse
variable (W : B → Word A n)

open scoped ENNReal
variable [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
    (ν : Measure B) [IsProbabilityMeasure ν]

variable {S : Set (Path A)}

omit [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B] in
theorem invariant (stable : shift 1 ⁻¹' S = S) (j : ℕ) :
    atTime W j ⁻¹' S = spell W ⁻¹' S := by
  induction j with
  | zero => rw [show atTime W 0 = spell W by funext w; simp [atTime]]
  | succ j ih =>
    have e : atTime W (j+1) = shift 1 ∘ atTime W j := funext fun w => (step W w j).symm
    rw [e,Set.preimage_comp,stable,ih]

theorem zero (mS : MeasurableSet S) (stable : shift 1 ⁻¹' S = S)
    (zero : Line.independent ν (spell W ⁻¹' S) = 0) : mean W ν S = 0 := by
  rw [weigh _ _ mS]
  exact Finset.sum_eq_zero fun j _ => by rw [invariant W stable,zero,zero_mul]

theorem ergodic : Ergodic (shift 1) (law W ν).μ := by
  refine ⟨steady W ν,⟨?_⟩⟩
  intro S hs inv
  rw [eventuallyConst_set',ae_eq_empty,ae_eq_univ]
  have id : spell W ∘ shift 1 = atTime W n := funext fun w => (next_word W w).symm
  have stable : shift 1 ⁻¹' (spell W ⁻¹' S) = spell W ⁻¹' S := by
    rw [←Set.preimage_comp,id,invariant W inv]
  rcases (Line.bernoulli ν).invariant_trivial one_pos ((meas_spell W) hs) stable with e | e
  · exact Or.inl (zero W ν hs inv e)
  exact Or.inr (zero W ν hs.compl (by rw [preimage_compl,inv]) e)

end Pulse
end Variation

end CutOverlaps.History.Sets
