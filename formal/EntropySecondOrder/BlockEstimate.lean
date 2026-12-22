import EntropySecondOrder.BlockMeasure
import EntropySecondOrder.Estimate

/-!
# The test estimate for every finite product and every retained subset
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

open EntropyIncrements

open EntropyIncrements.Gauss.Correlated

namespace Block
variable {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
  [∀ i, Fintype (Ω i)] {w : ∀ i, Ω i → ℝ}
  (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
  (X : ∀ i, Ω i → ℝ) (A : Finset I)

include hw hs

theorem cost_integrable {s : ℝ} (h : 0 ≤ s) : Integrable (cost w X A s) := by
  have hi := profile_integrable
    (channel _ (blockSum X univ) (weight_pos hw) (weight_sum hs))
  apply (hi.const_mul (exp (2*s))).mono' (cost_measurable hw hs X A s).aestronglyMeasurable
  refine Eventually.of_forall fun t => ?_
  rw [Real.norm_of_nonneg (cost_bounds hw hs X A h t).1]
  exact (cost_bounds hw hs X A h t).2

theorem estimate :
    Estimate (entropy (Gauss.weight w) (blockSum X A))
      (fisher (Gauss.weight w) (blockSum X univ))
      (remainder (Gauss.weight w) (blockSum X univ))
      (fun t => projectedVar w A (sample (Gauss.weight w) (blockSum X univ) t)) where
  bounds h := cost_bounds hw hs X A h
  integrable h := cost_integrable hw hs X A h
  splice_bound {s c} h hc := by
    have he : (fun t => (signal hw hs X A).penalty s (family hw hs X A t)) =
        cost w X A s := funext (cost_eq hw hs X A s)
    have hi := he.symm ▸ cost_integrable hw hs X A h
    change _ ≤ splice c (exp (∫ t, cost w X A s t))
    rw [← he]
    exact (signal hw hs X A).test_comparison hc h (admissible hw hs X A) hi

end Block
end EntropySecondOrder
