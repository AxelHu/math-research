import CutOverlaps.FrameCount

/-! A fixed finite choice of packet parameters, independent of
the source length and the number of superblocks. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Frames

open Real
structure Pace (d : ℕ) where
  q : ℕ
  k : ℕ
  b : ℕ
  l : ℕ
  r : ℕ
  δ : ℝ
  η : ℝ
  blocks : 0 < q
  step : 0 < k
  reserve : 0 < b
  room : b ≤ l
  copies : 0 < r
  margin : 0 < δ
  threshold : 0 < η
  offset : 2*d*2^k ≤ 2^b

namespace Pace

variable {d : ℕ} (a : Pace d)

def span := a.q*a.k+a.l

def delay (i : ℕ) := i*a.k+a.b

def weight := 2*a.δ*a.k

def fixed := (a.q:ℝ) *
  (a.weight*((4:ℝ)^a.b/(a.r*a.η)) + Packet.overhead d) + 4*d + a.r*(3*(d:ℝ))

theorem delayed (i : ℕ) : 0 < a.delay i := Nat.add_pos_right _ a.reserve

theorem within {i : ℕ} (hi : i < a.q) : a.delay i ≤ a.span :=
  Nat.add_le_add (Nat.mul_le_mul_right _ hi.le) a.room

theorem positive : 0 < a.weight := by
  have h := a.step
  have e := a.margin
  unfold weight
  positivity

theorem fixed_nn : 0 ≤ a.fixed := by
  have w := a.positive
  have h := a.threshold
  unfold fixed Packet.overhead
  positivity

end Pace

end CutOverlaps.Dictionary.Frames
