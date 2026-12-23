import CutOverlaps.HistoryProfileGate

/-! The common entropy input for the ordinary and repeated packet
gates. The only information about the hidden input is its averaged
short-window deficit at every evaluation point. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Gate
open Cells Components Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

open Angles
variable {X Y W : Type} (A : X → Piece G) (R : Y → Piece G) (B : W → Piece G)
    (L : Bool → Piece G) (T : Fin J → Piece G)

variable {N : ℕ} {δ ε η : ℝ}

def Lower (L : Bool → Piece G) (T : Fin J → Piece G) (M N : ℕ) (δ ε h : ℝ) :=
  ∀ {X Y W : Type}
    [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [Nonempty Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype W] [Nonempty W] [MeasurableSpace W] [MeasurableSingletonClass W]
    (μ : Measure X) [IsProbabilityMeasure μ]
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (τ : Measure W) [IsProbabilityMeasure τ]
    (A : X → Piece G) (R : Y → Piece G) (B : W → Piece G),
    (∀ y : unitInterval,
      Profile.deficit (τ.map (fun w => (B w).act y)) N J δ ≤ ε*N*J) →
    h ≤ entropy (GroupGain.draw ((μ.prod ν).prod (Cylinder.coin J)) τ M) univ
      (GroupGain.level (signal A R B L T) M N) (Dictionary.label Prod.fst)

def Gain (L : Bool → Piece G) (T : Fin J → Piece G) (M N : ℕ) (δ ε η : ℝ) :=
  Lower L T M N δ ε ((1-η)*N + GroupGain.loss 7)

theorem gain_of_half (room : GroupGain.loss 7 ≤ η/2*N)
    (h : Lower L T M N δ ε ((1-η/2)*N)) : Gain L T M N δ ε η := by
  intro X Y W _ _ _ _ _ _ _ _ _ _ _ _ μ _ ν _ τ _ A R B ok
  exact le_trans (by linarith only [room]) (h μ ν τ A R B ok)

theorem absorb (pos : 0 < η) : ∀ᶠ N : ℕ in atTop, GroupGain.loss 7 ≤ η/2*N := by
  obtain ⟨m,h⟩ := exists_nat_gt (GroupGain.loss 7 / (η/2))
  filter_upwards [eventually_ge_atTop m] with N le
  rw [mul_comm]
  exact ((div_lt_iff₀ (half_pos pos)).mp (h.trans_le (Nat.cast_le.mpr le))).le

end CutOverlaps.History.Gate
