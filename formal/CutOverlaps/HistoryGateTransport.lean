import CutOverlaps.HistoryGateDerivative
import CutOverlaps.GroupGainTransport

/-! Transport to the actual derivative cell; the known correction
can be discarded at a price of at most log₂ 7 bits. -/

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

open Probe

def Precise (D : Distortion.Data G.map Line.segment) (M n : ℕ) :=
  2*M*(D.rate / Real.log 2) * period (2*n) ≤ period n

omit [Fintype σ] [Nonempty σ] in
theorem precise (D : Distortion.Data G.map Line.segment) (M : ℕ) :
    ∀ᶠ n in atTop, Precise D M n := by
  have h : Tendsto (fun n => 2*M*(D.rate / Real.log 2) * period n) atTop (𝓝 0) := by
    simpa only [mul_zero] using Ball.periods_zero.const_mul (2*M*(D.rate / Real.log 2))
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n small
  rw [Precise,two_mul n,period_add,←mul_assoc]
  exact mul_le_of_le_one_left (period_pos _).le (le_of_lt small)

theorem transport {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Cells Ω) (f g t : Ω → ℝ)
    (fixed : ∀ z w, w ∈ P.atPoint z → t w = t z)
    (small : ∀ z, |g z - (f z + t z)| ≤ period n) :
    entropy μ univ (Dictionary.label (fun z => GroupGain.bin n (f z))) P ≤
      entropy μ univ (scalar n g) P + GroupGain.loss 7 := by
  refine GroupGain.transport (L := n) (C := 1) (MeasurePreserving.id μ)
    (scalar n g) P P (fun _ => Subset.rfl) f g ?_ t fixed ?_
  · intro u v h
    exact Phase.close (congrFun h ())
  intro z
  rw [Nat.cast_one,one_mul]
  exact small z

variable [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

theorem derivative_entropy (ok : Precise D M n)
    (first : ∀ x, ((2*n:ℕ):ℝ) ≤ (A x).cost) (last : ∀ y, ((2*n:ℕ):ℝ) ≤ (R y).cost)
    (μ : Measure (GroupGain.Draw (MultiEnv X Y J) W M)) [IsProbabilityMeasure μ]
    (y : unitInterval) :
    entropy μ univ (GroupGain.level (signal A R B L T) M n) (Dictionary.label Prod.fst) ≤
    entropy μ univ (scalar n (fun u => radial (deriv (composite A R B L T M u).wordFun y)))
      (Dictionary.label Prod.fst) + GroupGain.loss 7 := by
  refine transport μ (Dictionary.label Prod.fst) (GroupGain.selected (signal A R B L T) M)
    (fun u => logD (composite A R B L T M u) y) (fun u => offset A R y u.1) ?_ ?_
  · exact fun _ _ h => congrArg (fun s => offset A R y s) h
  exact fun u => (derivative_bound A R B L T D first last M u y).trans ok

end CutOverlaps.History.Gate
