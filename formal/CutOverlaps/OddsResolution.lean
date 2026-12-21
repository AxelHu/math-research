import CutOverlaps.OddsScalar

/-! No independent-sum inequality is needed as an
external input at this endpoint. The sparse-resolution
experiment remains a separate hypothesis. -/

noncomputable section
open MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Similarity

variable {A K : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] [Fintype K] {p : Process A}
    {r : A → ℝ} {U : A → Module.End ℝ (EuclideanSpace ℝ K)}
    {c : A → EuclideanSpace ℝ K} {D : ℝ}

theorem euclidean (hp : p.Positive)
    (positive : ∀ a, 0 < r a) (small : ∀ a, r a < 1) (zero : rateOf U p = 0)
    (resolve : ∀ γ : ℝ, 0 < γ →
      D*exponent p r + γ < rateOf (Affine.letter (parts r U) c) p →
      Affine.Frequent p (Odds.loss K).gauge (parts r U) c (fun i => bits (r i)) γ) :
    rateOf (Affine.letter (parts r U) c) p ≤ D*exponent p r :=
  ordinary (Odds.loss K) hp positive small zero resolve

end CutOverlaps.Dictionary.Similarity
