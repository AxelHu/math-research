import CutOverlaps.PairSwap
import CutOverlaps.GroupGainHypothesis

/-! A single entropy increment, with no choice of outer input
or word depending on the source. The length may be increased
after the number of independent groups is chosen. -/

noncomputable section
open MobiusOverlaps.Cuts Filter
namespace CutOverlaps.Line.SwapPair
open GroupGain TestGeometry

variable {A : Type*} [Nonempty A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {f : A → ℝ → ℝ} (q : SwapPair f) (p : Process A)

def Increments : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c : ℝ, 0 < c ∧ ∃ C : ℕ, ∀ᶠ L : ℕ in atTop,
    ∀ b : ℕ, C*(L+1) ≤ b → ∀ W : Word A b, ∀ x ∈ segment,
      Increment (Angles.marginal p b) L δ c (fun v => q.signal W (product f v x))

end CutOverlaps.Line.SwapPair
