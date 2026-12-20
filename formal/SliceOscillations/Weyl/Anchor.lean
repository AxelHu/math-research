import SliceOscillations.Weyl.MaxPair

/-! A block of any fixed positive length, arbitrarily late, can have its
second moment as close to the angular moment from below as desired. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Weyl.Anchor

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Paths Tracks Scalars Scales

def pair (n : ℕ) (p q : Space) :=
  Averages.Maximal.avg (fun i => (q.2 i - p.2 i)^2) n

theorem continuous (n : ℕ) (p : Space) : Continuous (pair n p) := by
  unfold pair Averages.Maximal.avg
  exact continuous_const.mul (continuous_finset_sum _ fun i _ =>
    (((continuous_apply i).comp continuous_snd).sub continuous_const).pow 2)

theorem square (p : Space) (s n : ℕ) (z : Torus) :
    pair n (move s p) (Tracks.zero z) = Windows.mean p MaxPair.square s n := by
  rw [Windows.formula]
  simp only [pair,move,Tracks.zero,Pi.zero_apply,zero_sub,neg_sq,Windows.obs]
  rfl

theorem difference (p : Space) (s k n : ℕ) :
    pair n (move s p) (move (s+k) p) = Differences.gap p.2 k s n := by
  simp only [pair,move,Differences.gap,Extrema.BlockMath.block,Distribution.Pairs.squaredGap]
  apply congrArg (fun f => Averages.Maximal.avg f n)
  funext i
  rw [Nat.add_comm (s+k) i,← Nat.add_assoc,Nat.add_comm s i]

theorem upper {x : Torus} {y : ℝ} (h : Paths.Main.Good x y)
    {b : ℝ} (a : b < MaxPair.moment) {n : ℕ} (t : 0 < n) (L : ℕ) :
    ∃ s ≥ L, b < Windows.mean (Optimal.start x y) MaxPair.square s n := by
  have f : Continuous MaxPair.square := by unfold MaxPair.square; fun_prop
  have eq : (∫ p, MaxPair.square p ∂Extreme.fibre 1) = MaxPair.moment := by
    rw [Profile.fibre f]
    simp only [Profile.value,Radial.one,MaxPair.moment,Radial.angular]
  exact Attain.above (Optimal.compact h) (Extreme.on_hull (Tracks.closed _ _) (endpoints h).2)
    f (a.trans_eq eq.symm) t L

end SliceOscillations.Weyl.Anchor
