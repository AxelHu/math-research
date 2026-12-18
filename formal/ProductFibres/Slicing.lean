import ConditionalPowers.FibreMeasure
import Mathlib.Analysis.Normed.Group.Uniform

/-! The slicing upper bound needed in the proof of the pinned-distance
set theorem. The parameter is true scalar Lebesgue measure. -/

noncomputable section
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal

namespace ProductFibres
open ConditionalPowers.Coarea

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

theorem scalar_pinned_upper {s : Set X} {observation : X → ℝ}
    (h : LocallyLipschitzOn s observation) :
    ∀ᵐ r ∂(volume : Measure ℝ), dimH {x ∈ s | observation x=r} ≤ dimH s-1 :=
  scalar_dimH_fibre_locally h

theorem scalar_pinned_essSup_upper {s : Set X} {observation : X → ℝ}
    (h : LocallyLipschitzOn s observation) :
    essSup (fun r => dimH {x ∈ s | observation x=r}) (volume : Measure ℝ) ≤ dimH s-1 :=
  essSup_le_of_ae_le _ (scalar_pinned_upper h)

theorem pinned_distance_upper (s : Set X) (p : X) :
    ∀ᵐ r ∂(volume : Measure ℝ), dimH {x ∈ s | dist x p=r} ≤ dimH s-1 :=
  scalar_pinned_upper (LipschitzWith.locallyLipschitz
    (LipschitzWith.of_dist_le_mul (K:=1) fun x y => by
      simpa [Real.dist_eq] using abs_dist_sub_le x y p)).locallyLipschitzOn

variable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
variable [MeasurableSpace E] [BorelSpace E]

/-- A different norm on the same finite-dimensional ambient space is
allowed, using its Lipschitz constant in the reference metric. -/
theorem pinned_norm_upper (s : Set E) (p : E) {N : E → ℝ} {C : ℝ≥0}
    (hN : LipschitzWith C N) :
    ∀ᵐ r ∂(volume : Measure ℝ), dimH {x ∈ s | N (x-p)=r} ≤ dimH s-1 := by
  have trans : LipschitzWith 1 (fun x : E => x-p) := LipschitzWith.of_dist_le_mul fun x y => by
    simp
  exact scalar_pinned_upper (hN.comp trans).locallyLipschitz.locallyLipschitzOn

end ProductFibres
