import CutOverlaps.PlaceSelectLocateDisc

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Locate
open DistinctPressure DistinctPressure.PacketGain Localization

variable {x y z u : ℂ} {R h C a t r : ℝ} {j b v e : ℕ} {f : ℂ → ℂ}

/-- Remove the disks with twice the reference radius, obtaining a
complete disk on which the oscillation estimate can be used. -/
def Outside (Z : Finset ℂ) (v : ℕ) (x : ℂ) := ∀ z ∈ Z, 2*period v ≤ dist x z

theorem trace {Z : Finset ℂ} (pr : 0 < r) (unit : 32*r ≤ 1) (room : period v ≤ r/2)
    (large : 1 < C) (smooth : Localization.Bounded f u r C) (hx : dist x u ≤ r/2)
    (out : Locate.Outside Z v x) (good : Local f u r C (period v) k Z) :
    Trace f x v k := by
  have touch (z : ℂ) (hz : dist z x ≤ period v) : Safe Z u r (period v) z := by
    refine ⟨(dist_triangle z x u).trans (by linarith only [hx,hz,room]),?_⟩
    intro w hw
    linarith only [out _ hw,hz,dist_triangle x z w,dist_comm x z]
  have seen := touch x (by rw [dist_self]; exact (period_pos _).le)
  have pos := period_pos v
  refine ⟨?_,fun _ hy => good.live _ (touch _ hy),?_,smooth.smooth.mono ?_⟩
  · intro j space
    have le := (good.cost x seen).trans
      (mul_le_mul_of_nonneg_left (price_le pr unit) (Nat.cast_nonneg _))
    have le' : (k:ℝ)*(5+v) ≤ j := by exact_mod_cast space
    have gap := mul_le_mul_of_nonneg_right le' (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    rw [←Real.log_lt_log_iff (period_pos _) (good.live x seen),period_log]
    unfold deficit at le
    linarith only [gap,le,Real.log_pos large]
  · intro y z hy hz h
    have lp := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have low := good.live y (touch _ hy)
    have hi := good.live z (touch _ hz)
    rw [←Real.log_le_log_iff low (by positivity), Real.log_mul (by norm_num) hi.ne',
      ←sub_le_iff_le_add]
    apply (good.oscillation y z (touch _ hy) (touch _ hz)).trans
    calc
      _ ≤ k*(12*Real.log 2/period v)*dist y z := by
        gcongr
        exact speed_le pos (by linarith)
      _ = (12*k*dist y z)*(Real.log 2/period v) := by ring
      _ ≤ period v*(Real.log 2/period v) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = Real.log 2 := by field_simp
  intro y hy
  exact mem_closedBall.mpr ((touch y (mem_closedBall.mp hy)).1.trans (by linarith))

end Locate

end CutOverlaps.History.Sets
