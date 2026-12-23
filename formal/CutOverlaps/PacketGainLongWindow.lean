import CutOverlaps.PacketGainLongLocation
import CutOverlaps.PacketGainTuneSchedule

/-! Reuse the first pressure window with length parameter
n times the number of targets. This pays simultaneously
for all possible real exponents in the terminal comparison. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open Phase Probe Decision Angles CollisionSum

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l j : ℕ} {X D : Type}

namespace LongRow

variable {q : Source K} (r : Original G q) (put : D → X → q.A)
    (g : q.A → D) (u : q.A → X)
    {R x : ℝ} {h : Word D k}
local notation "FX" => (q.coarseRow g u k R x)
local notation "FH" => (Cells.pair FX (q.later k l))


open Localization
variable {s d A p ε b : ℝ} {V B W v : ℕ} {C : Charts s} [Fintype X] [Nonempty X]

theorem at_window (E : Extend G s) (sch : Schedule C 0 d p 0 W V B)
    (long : 0 < n) (small : b ≤ Defect.resolution n 0/4)
    (card : (Fintype.card (Row X k):ℝ) ≤ (2:ℝ)^(p*n))
    (rates : Rates C (V*n) (depth b) (2*depth x) (2*depth b) ε (Scale.radius A x))
    (bound : ∀ z : Word q.A l, B*(n:ℝ) ≤ (r.row z).cost)
    (power : ∀ x, q.seedLaw.real {z | (z:ℝ) ∈ Icc x (x+period (W*n))} ≤
      (2:ℝ)^(-d*(↑(W*n:ℕ):ℝ)+2*n)) :
    ∃ bad : Set (Path q.A), MeasurableSet bad ∧
      q.paths.real bad ≤ 1/(Fintype.card (Row X k):ℝ) ∧
      ∀ w ∉ bad, ∀ i m, Localization.Pair (base r put g k w i) (base r put g k w m)
        (after r k l w) (depth b) ε (Scale.radius A x) := by
  have step := Nat.mul_le_mul_left 2 (depth_mono small)
  have thin (z : Word q.A l) := (sch.short long (i := 0) le_rfl (bound z)).mono
    (Nat.mul_le_mul_left _ step)
  have room : 6*period (V*n) ≤ period (W*n) := by
    have wide := sch.margin long
    rw [mul_zero,Real.rpow_zero,mul_one] at wide
    linarith only [wide,period_pos (V*n)]

  have ball := small_ball r (fun z => (thin z).span) room power
  apply locate r put g E rates thin (by positivity) ball
  refine le_trans ?_ (sch.mass long (i := 0) le_rfl le_rfl card)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ step))

end LongRow
end DistinctPressure.PacketGain
