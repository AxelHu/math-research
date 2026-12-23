import CutOverlaps.HistoryGateGain

/-! Quantifier order for both gates. The group count and tolerance
precede the choice of separated alphabet and of the shift length. -/

noncomputable section
open Filter Set DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
namespace CutOverlaps.History.Gate

def Available {σ : Type*} [Fintype σ] [Nonempty σ] (G : Generators σ) :=
  ∀ δ η : ℝ, 0 < δ → 0 < η → ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℕ, 0 < M ∧
    ∀ᶠ J : ℕ in atTop, ∃ (L : Bool → Piece G) (T : Fin J → Piece G),
      ∀ᶠ N in atTop, Gain L T M N δ ε η

end CutOverlaps.History.Gate
