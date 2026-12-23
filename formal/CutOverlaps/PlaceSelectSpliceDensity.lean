import CutOverlaps.PlaceSelectSpliceWeights
import Mathlib.Probability.ProbabilityMassFunction.Constructions

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Normal
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

def pointPMF (n : ℕ) : PMF ↥(level F n) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (p.mass n x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => (p.mass_pos x).le),
      p.mass_total,ENNReal.ofReal_one])

def sampler (n : ℕ) [MeasurableSpace ↥(level F n)] : Measure ↥(level F n) :=
  (p.pointPMF n).toMeasure

instance sampler_probability (n : ℕ) [MeasurableSpace ↥(level F n)] :
    IsProbabilityMeasure (p.sampler n) := by
  unfold sampler
  infer_instance

theorem singleton [MeasurableSpace ↥(level F n)] [MeasurableSingletonClass ↥(level F n)]
    (x : ↥(level F n)) : (p.sampler n).real {x} = p.mass n x := by
  rw [measureReal_def,sampler,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (p.mass_pos x).le

end Normal

end CutOverlaps.History.Sets
