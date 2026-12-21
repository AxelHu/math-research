import CutOverlaps.RatioFrequent

/-! The sparse-resolution implication separated from the
remaining argument. The threshold and the cost of the
linear factors appear additively. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Affine

variable {A E G L : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] [AddCommMonoid E] [PseudoMetricSpace E] [Fintype G]
    {p : Process A} {g : Gauge E} {τ : A → ℝ} {f : A → AddMonoid.End E}
    {c : A → E} {J : ℝ}

theorem endpoint (a : Grids g G L) (hp : p.Positive) (speed : ∀ a, 0 < τ a)
    (resolve : ∀ γ : ℝ, 0 < γ → J + γ < rateOf (letter f c) p →
      Frequent p g f c τ γ) :
    rateOf (letter f c) p ≤ J + rateOf f p := by
  by_contra! gap
  let γ := (rateOf f p + (rateOf (letter f c) p - J))/2
  have rich : rateOf f p < γ := by unfold γ; linarith only [gap]
  have ok : J + γ < rateOf (letter f c) p := by unfold γ; linarith only [gap]
  exact rich.not_ge (upper a hp speed (resolve γ
    ((entropy_nonnegative p f).trans_lt rich) ok))

end CutOverlaps.Dictionary.Affine
