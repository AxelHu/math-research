import CutOverlaps.PacketGainBlProd

/-! Uniform localization under an arbitrary sampled prefix.
The two thresholds may be quite different. -/

noncomputable section
open Set Metric CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Localization
open Components Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {r ε : ℝ} {k : ℕ}

open Extend Phase
variable {v j l : ℕ} {a b : ℝ} {C : Charts r}

open MeasureTheory
variable {I Y : Type*} [Fintype I] [MeasurableSpace Y]
    {ν : Measure Y} [IsProbabilityMeasure ν] {p : ℝ}

def expense (C : Charts r) (l : ℕ) (I : Type*) [Fintype I] :=
  Fintype.card I ^ 2 * (C.centers.card * (2^C.steps*l))

theorem sample (E : Extend G r) (h : Rates C v j k l a b) (U : I → Piece G)
    (H : Y → Piece G)
    (short : ∀ y, Short (H y) (2^C.steps*l) (period v))
    (pos : 0 ≤ p) (ball : SmallBall ν (fun y => (H y).act 0) (period v) p) :
    ∃ bad : Set Y, ν.real bad ≤ (expense C l I:ℝ) * p ∧
      ∀ y ∉ bad, ∀ i m, Pair (U i) (U m) (H y) j a b := by
  obtain ⟨S,size,good⟩ := family E h U
  refine ⟨_,(ball.outside S).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr size) pos),?_⟩
  intro y hy
  exact good _ (short y) (not_not.mp hy)

end DistinctPressure.PacketGain.Localization
