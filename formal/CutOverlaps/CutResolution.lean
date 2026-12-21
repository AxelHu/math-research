import CutOverlaps.CutLoss

/-! The only dispersion input for this endpoint is a
one-dimensional scalar threshold estimate. The remaining
sparse-resolution experiment is stated separately. -/

noncomputable section
open MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Similarity

variable {A K : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] [Fintype K] {p : Process A}
    {r : A → ℝ} {U : A → Module.End ℝ (EuclideanSpace ℝ K)}
    {c : A → EuclideanSpace ℝ K} {D C : ℝ}

theorem threshold (nn : 0 ≤ C) (scalar : Narrow.uniform K C) (hp : p.Positive)
    (positive : ∀ a, 0 < r a) (small : ∀ a, r a < 1) (zero : rateOf U p = 0)
    (resolve : ∀ γ : ℝ, 0 < γ →
      D*exponent p r + γ < rateOf (Affine.letter (parts r U) c) p →
      Affine.Frequent p (Narrow.loss nn scalar).gauge (parts r U) c (fun i => bits (r i)) γ) :
    rateOf (Affine.letter (parts r U) c) p ≤ D*exponent p r :=
  ordinary (Narrow.loss nn scalar) hp positive small zero resolve

end CutOverlaps.Dictionary.Similarity
