import CutOverlaps.SpreadVectors

/-! Ordinary translated grids in Euclidean space.
Independent-sum loss and the sparse-resolution implication
are explicit inputs, with uniformity only as displayed. -/

noncomputable section
open MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Similarity
open Dyadic

variable {A K : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] [Fintype K] {p : Process A}
    {r : A → ℝ} {U : A → Module.End ℝ (EuclideanSpace ℝ K)}
    {c : A → EuclideanSpace ℝ K} {D : ℝ}

theorem ordinary (loss : Loss (euclidean K).three (ball K)) (hp : p.Positive)
    (positive : ∀ a, 0 < r a) (small : ∀ a, r a < 1) (zero : rateOf U p = 0)
    (resolve : ∀ γ : ℝ, 0 < γ →
      D*exponent p r + γ < rateOf (Affine.letter (parts r U) c) p →
      Affine.Frequent p loss.gauge (parts r U) c (fun i => bits (r i)) γ) :
    rateOf (Affine.letter (parts r U) c) p ≤ D*exponent p r :=
  from_resolution loss.grids hp positive small zero resolve

end CutOverlaps.Dictionary.Similarity
