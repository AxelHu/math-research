import CutOverlaps.RatioEndpoint

/-! Under the stated sparse-resolution input, zero
entropy rate of the orthogonal products suffices.
The proof here only uses linearity of the unscaled maps. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Dictionary.Similarity
open Affine

variable {A E G L : Type*} [MeasurableSpace A] [Nonempty A] [Fintype A]
    [MeasurableSingletonClass A] [AddCommMonoid E] [Module ℝ E]
    [PseudoMetricSpace E] [Fintype G] {p : Process A} {g : Gauge E}
    {r : A → ℝ} {U : A → Module.End ℝ E} {c : A → E} {D : ℝ}

def exponent (p : Process A) (r : A → ℝ) := ∫ x, bits (r (x 0)) ∂p.law

omit [MeasurableSpace A] [Nonempty A] [Fintype A] [MeasurableSingletonClass A] in
theorem duration (positive : ∀ a, 0 < r a) (small : ∀ a, r a < 1) (a : A) :
    0 < bits (r a) :=
  div_pos (neg_pos.mpr (Real.log_neg (positive a) (small a))) log_two_pos

theorem charged (a : Grids g G L) (hp : p.Positive)
    (positive : ∀ a, 0 < r a) (small : ∀ a, r a < 1)
    (resolve : ∀ γ : ℝ, 0 < γ →
      D*exponent p r + γ < rateOf (Affine.letter (parts r U) c) p →
      Frequent p g (parts r U) c (fun i => bits (r i)) γ) :
    rateOf (Affine.letter (parts r U) c) p ≤ D*exponent p r + rateOf U p :=
  (Affine.endpoint a hp (duration positive small) resolve).trans
    (add_le_add le_rfl (rate_le p r U))

theorem from_resolution (a : Grids g G L) (hp : p.Positive)
    (positive : ∀ a, 0 < r a) (small : ∀ a, r a < 1) (zero : rateOf U p = 0)
    (resolve : ∀ γ : ℝ, 0 < γ →
      D*exponent p r + γ < rateOf (Affine.letter (parts r U) c) p →
      Frequent p g (parts r U) c (fun i => bits (r i)) γ) :
    rateOf (Affine.letter (parts r U) c) p ≤ D*exponent p r := by
  simpa only [zero,add_zero] using charged a hp positive small resolve

end CutOverlaps.Dictionary.Similarity
