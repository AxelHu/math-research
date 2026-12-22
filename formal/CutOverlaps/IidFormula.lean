import CutOverlaps.StepInterval
import CutOverlaps.IidEntropy
import CutOverlaps.IidStationary

/-! Distinct-product entropy and the exponent of the unique invariant
measure for a positive probability vector. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
open MeasureTheory hiding cylinder
open scoped Classical
namespace CutOverlaps.Line.Iid
open Components TestGeometry

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (ν : Measure A) [IsProbabilityMeasure ν] {n : ℕ}

variable [Nonempty A] {f : A → ℝ → ℝ} (sys : Interval f)
    (μ : Measure segment) [IsProbabilityMeasure μ]

theorem formula (moves : ¬ ∃ x ∈ segment, ∀ a, f a x = x)
    (positive : ∀ i, 0 < ν.real {i}) (fixed : Invariant ν sys μ) :
    0 < chi ν f μ ∧ ∃ R : ℝ, Tendsto (fun m : ℕ => shannon ν f m / (m:ℝ)) atTop (𝓝 R) ∧
      Ball.Hausdorff (μ.map (Subtype.val : segment → ℝ)) (min 1 (R / chi ν f μ)) := by
  obtain ⟨_,meas,hχ,R,limit,dim⟩ := sys.independent moves ν positive
  rw [exponent_eq ν sys μ fixed meas] at hχ dim
  rw [identify ν sys μ fixed meas]
  simp only [entropy] at limit
  exact ⟨hχ,R,limit,dim⟩

variable (q : A → ℝ)

def law : Measure A := ∑ i, ENNReal.ofReal (q i) • Measure.dirac i

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem probability_law (pos : ∀ i, 0 < q i) (total : ∑ i, q i = 1) :
    IsProbabilityMeasure (law q) := by
  constructor
  rw [law,Measure.finset_sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (pos i).le),total,ENNReal.ofReal_one]

omit [Nonempty A] in
theorem letter (pos : ∀ i, 0 < q i) (a : A) : (law q).real {a} = q a := by
  rw [measureReal_def,law,Measure.finset_sum_apply,Finset.sum_eq_single a]
  · simp [Measure.smul_apply,ENNReal.toReal_ofReal (pos a).le]
  · intro b _ h
    simp [Measure.smul_apply,h]
  simp

end CutOverlaps.Line.Iid
