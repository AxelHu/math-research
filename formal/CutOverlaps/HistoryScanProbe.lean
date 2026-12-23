import CutOverlaps.HistoryScanRatios
import CutOverlaps.ClockPacketPhysical

/-! Tests on the physical plane. The extension uses a
single real-valued test in both coordinates. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components

open Step.Plane

structure Test (r : ℝ) (g : ℂ → ℝ) : Prop where
  pos : 0 < r
  bound : ∀ z, g z ∈ Icc 0 1
  speed : ∀ z w, |g z - g w| * r ≤ 2*dist z w

def clip (t : ℝ) := max 0 (min 1 t)

theorem clip_range (t : ℝ) : clip t ∈ Icc 0 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clip_fix {t : ℝ} (h : t ∈ Icc 0 1) : clip t = t := by
  rw [clip,min_eq_right h.2,max_eq_right h.1]

theorem clip_speed (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
  have bound (a b : ℝ) : clip a - clip b ≤ |a-b| := by
    refine sub_le_iff_le_add.mpr (max_le (by
      linarith only [abs_nonneg (a-b),(clip_range b).1]) ?_)
    by_cases high : 1 ≤ b
    · have e : clip b = 1 := by rw [clip,min_eq_left high,max_eq_right zero_le_one]
      exact (min_le_left _ _).trans (by linarith only [abs_nonneg (a-b),e])
    have low : b ≤ clip b := by
      rw [clip,min_eq_right (not_le.mp high).le]
      exact le_max_right _ _
    exact (min_le_right _ _).trans (by linarith only [le_abs_self (a-b),low])
  exact abs_le.mpr ⟨by linarith only [bound y x,abs_sub_comm x y],bound x y⟩

variable {r : ℝ} {g : ℂ → ℝ}

theorem Test.continuous (t : Test r g) : Continuous g := by
  have lip : LipschitzWith ⟨2/r,by have := t.pos; positivity⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [NNReal.coe_mk,Real.dist_eq,div_mul_eq_mul_div,le_div_iff₀ t.pos]
    exact t.speed x y
  exact lip.continuous

theorem Test.delta (t : Test r g) (a x y : ℂ) :
    |(g (x+a) - g x) - (g (y+a) - g y)| * r ≤ 4*dist x y := by
  have h := t.speed (x+a) (y+a)
  rw [dist_add_right] at h
  rw [sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) t.pos.le).trans ?_
  linarith only [h,t.speed x y]

end CutOverlaps.History.Sets.Scan
