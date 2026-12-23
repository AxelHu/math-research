import CutOverlaps.PlaceSelectPulseSpell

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

open ProbabilityTheory

def mean : Measure (Path A) :=
  ((Cylinder.coin n).prod (Line.independent ν)).map (lay W)

instance probability : IsProbabilityMeasure (mean W ν) :=
  Measure.isProbabilityMeasure_map (meas_lay W).aemeasurable

theorem weigh {S : Set (Path A)} (mS : MeasurableSet S) :
    mean W ν S =
      ∑ i : Fin n, Line.independent ν (atTime W i ⁻¹' S) * (n:ℝ≥0∞)⁻¹ := by
  rw [mean,Measure.map_apply (meas_lay W) mS,Measure.prod_apply ((meas_lay W) mS),
    lintegral_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  have one : Cylinder.coin n {i} = (n:ℝ≥0∞)⁻¹ := by
    rw [Cylinder.coin,uniformOn_univ]
    simp
  rw [one]
  rfl

theorem rotate {M : Type*} [AddCommMonoid M] (f : ℕ → M) (eq : f n = f 0) :
    ∑ i : Fin n, f (i.val+1) = ∑ i : Fin n, f i.val := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
    simp only [Fin.val_castSucc,Fin.val_last,Fin.val_zero,Fin.val_succ,eq,add_comm]

theorem steady : MeasurePreserving (shift 1) (mean W ν) (mean W ν) := by
  refine ⟨measurable_shift _,?_⟩
  ext S mS
  rw [Measure.map_apply (measurable_shift _) mS,weigh _ _ ((measurable_shift _) mS),
    weigh _ _ mS]
  let f := fun i => Line.independent ν (atTime W i ⁻¹' S) * (n:ℝ≥0∞)⁻¹
  have eq : f n = f 0 := by
    have mov : atTime W n = atTime W 0 ∘ shift 1 := by
      ext w
      rw [next_word]
      simp [atTime]
    have id := Line.independent_shift ν 1
    unfold f
    rw [mov,Set.preimage_comp,←Measure.map_apply (measurable_shift 1)
      ((meas_at W 0) mS),id]
  refine Finset.sum_congr rfl (fun i _ => ?_) |>.trans (rotate f eq)
  have e : shift 1 ∘ atTime W i = atTime W (i.val+1) := funext fun w => step W w i
  rw [←Set.preimage_comp,e]

def law : Law A := ⟨mean W ν,steady W ν⟩

end Pulse
end Variation

end CutOverlaps.History.Sets
