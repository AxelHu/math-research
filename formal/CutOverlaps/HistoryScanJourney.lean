import CutOverlaps.HistoryScanSteps

/-! Combined signed step formula on the complex plane.
The error is charged only for two partial steps; the number
of intermediate translations is arbitrary. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components


namespace Walk
open scoped BigOperators

variable {M : ℕ} {s r C ε : ℝ} {g : ℂ → ℝ}

def point (M k : ℕ) (x w : ℂ) := x + (((k:ℝ)-M:ℝ):ℂ)*w

def journey (M : ℕ) (g : ℂ → ℝ) (x w : ℂ) (s : ℝ) :=
  ∑ k ∈ Finset.range (2*M), weight M k s * (g (point M k x w + w) - g (point M k x w))

theorem journey_close (t : Test r g) (pos : 0 ≤ ε) (hs : |s| ≤ M)
    (x w : ℂ) (small : ‖w‖ ≤ ε*r) :
    |journey M g x w s - (g (x+(s:ℂ)*w) - g x)| ≤ 8*ε := by
  let f := fun a : ℝ => g (x + ((a-M:ℝ):ℂ)*w)
  have lip (a b : ℝ) : |f a-f b| ≤ 2*ε*|a-b| := by
    apply le_of_mul_le_mul_right _ t.pos
    refine (t.speed _ _).trans ?_
    rw [dist_eq_norm,add_sub_add_left_eq_sub,← sub_mul,← Complex.ofReal_sub,
      sub_sub_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have v := mul_le_mul_of_nonneg_left small (abs_nonneg (a-b))
    linarith only [v]
  have sum := partial_step (M := 2*M) (s:=s+M) f (by positivity) lip
    (by linarith only [(abs_le.mp hs).1])
    (by push_cast; linarith only [(abs_le.mp hs).2])
  have base := partial_step (M := 2*M) (s:=M) f (by positivity) lip
    (by positivity) (by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) M])
  have eq (k : ℕ) : f (k+1) = g (point M k x w + w) := by
    unfold f point
    congr 1
    push_cast
    ring
  have e : journey M g x w s = segment f (2*M) (s+M) - segment f (2*M) M := by
    rw [journey,segment,segment,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [weight,sub_mul,eq]
    rfl
  have e₁ : f (s+M) = g (x+(s:ℂ)*w) := by simp [f]
  have e₂ : f M = g x := by simp [f]
  rw [e,←e₁,←e₂]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp sum).1,(abs_le.mp base).2],
    by linarith only [(abs_le.mp sum).2,(abs_le.mp base).1]⟩

end Walk

end CutOverlaps.History.Sets.Scan
