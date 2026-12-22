import EntropySecondOrder.BlockEstimate
import EntropySecondOrder.EstimateLimit
import EntropyIncrements.Variance.Profile

/-!
# The test estimate for an arbitrary countable pair

The labels in a pair are independent. No common truncation with any
other pair is required, even when the sums have the same distribution.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

theorem entropy_cut {I : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
    {w : ∀ i, Ω i → ℝ} {s : ∀ i, ℕ → Finset (Ω i)}
    (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
    (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))
    (hmono : ∀ i, Monotone (s i)) (hcov : ∀ i x, ∃ n, x ∈ s i n)
    (X : ∀ i, Ω i → ℝ) (A : Finset I) :
    Tendsto (fun n => entropy (cutLaw w s n) (cutBlock X s n A))
      atTop (𝓝 (subsetEntropy w X A)) := by
  have heq (n : ℕ) : discreteEntropy (cutLaw w s n) (cutBlock X s n A) =
      entropy (cutLaw w s n) (cutBlock X s n A) :=
    discreteEntropy_eq_entropy _ (fun _ _ => Iff.rfl)
  simp_rw [← heq]
  exact cutWeight_discreteEntropy_tendsto hw hs he hmono hcov X A

open EntropyIncrements.Gauss.Factors

universe u
theorem factor_estimate (F : Factor.{u} ℝ) :
    Estimate F.L (F.profile univ).M F.eta F.Q := by
  have e (A : Finset Bool) := entropy_cut F.pos F.total F.finite
    (fun i => (F.stage i).mono) (fun i => (F.stage i).covers) F.X A
  let P := fun n => channel (F.wn n) (F.Yn n) (F.wn_pos n) (F.wn_sum n)
  exact Estimate.limit P (F.profile univ)
    (fun n => Block.estimate (F.v_pos n) (F.v_sum n) (F.restricted n) kept)
    (e kept) (e univ) F.full_limit F.eta_limit F.Q_limit

end EntropySecondOrder
