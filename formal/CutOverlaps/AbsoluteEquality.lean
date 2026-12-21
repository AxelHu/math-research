import CutOverlaps.NaturalMean

noncomputable section

/-! The exact affine product and the spelling counts
determine the natural word. This proves the opposite
rate inequality independently of variance sparsity. -/

open MeasureTheory MobiusOverlaps.Cuts Filter Topology Finset
namespace CutOverlaps.Dictionary.Natural
open Transfer

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} {s : A → RatioMark K} {c : A → Space K}
    {r : ClockRange s} {norm : Layout.normalized s c} {D : ℝ}

theorem observe (s : A → RatioMark K) (c : A → Space K) (n : ℕ) :
    ((productLabel (Affine.letter (RatioMark.linear s) c) n).pair
      (Similarity.counts A n)).refines (word s c n) := by
  intro x y h
  apply (word_at s c n x y).mpr
  have labels := (product_eq _ _ _ _).mp h.1
  have counts := h.2
  rw [Similarity.counts_at] at counts
  change Similarity.tally n y = Similarity.tally n x at counts
  unfold reading localCell depth Affine.point
  rw [labels,RatioMark.ratio_word,RatioMark.ratio_word,
    Similarity.scalars (fun a => (s a).ratio) n y,
    Similarity.scalars (fun a => (s a).ratio) n x,counts]

theorem lower_rate (hp : p.Positive) (exactDim : Ball.Exact (image r norm p) D) :
    D * chi p s ≤ actualRate p s c := by
  have lim := (rate_limit (Affine.letter (RatioMark.linear s) c) p).add
    (Similarity.negligible (Fintype.card A))
  rw [add_zero] at lim
  refine le_of_tendsto_of_tendsto (mean_equation hp exactDim) lim (Eventually.of_forall ?_)
  intro n
  dsimp only
  rw [←add_div]
  exact div_le_div_of_nonneg_right
    ((entropy_two p (observe s c n)).trans (add_le_add le_rfl (Similarity.price p n)))
    (Nat.cast_nonneg n)

end CutOverlaps.Dictionary.Natural

/-! The genuine rate equality, under exact dimension
of the coded law and a sparse count of absolute levels. -/

open MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Similarity
open Transfer

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A}
    {r : A → ℝ} {U : A → Module.End ℝ (Space K)}
    {c : A → Space K} {D : ℝ}

theorem equality (hp : p.Positive)
    (positive : ∀ a, 0 < r a) (small : ∀ a, r a < 1)
    (orthogonal : ∀ a x, ‖U a x‖ = ‖x‖)
    (bounded : ∀ a, ‖c a‖ + r a ≤ 1)
    (zero : rateOf U p = 0)
    (exactDim : Ball.Exact (Natural.image
      (ClockRange.make (RatioMark.maps r U positive small orthogonal) small)
      (c := c) bounded p) D)
    (levels : AbsoluteRare hp
      (ClockRange.make (RatioMark.maps r U positive small orthogonal) small) c) :
    rateOf (Affine.letter (parts r U) c) p = D*exponent p r :=
  le_antisymm (absolute hp positive small orthogonal bounded zero
    (Natural.estimate_of_exact hp exactDim) levels)
    (Natural.lower_rate hp exactDim)

end CutOverlaps.Dictionary.Similarity
