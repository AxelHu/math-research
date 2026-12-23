import CutOverlaps.PacketGainTrials
import CutOverlaps.PacketGainMetric

/-! Ordinary exponential component labels. Fixed refinements on
either side of the coarse label use the same cardinality budget. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Defect Angles Line

variable {α : Type*} [Monoid α] {S : Pressure.System α}
    {K : Set unitInterval} {p : ℕ → α → ℝ}


open Phase Components

variable {X : Type*} [MetricSpace X] {R : ℝ} {c d n : ℕ} {x y : X}

def coarse (R : ℝ) (n c : ℕ) : X → X := Scale.label (period (c*n) / R)

theorem coarse_nested (pos : 0 < R) (le : c ≤ d)
    (eq : coarse R n d x = coarse R n d y) : coarse R n c x = coarse R n c y := by
  have small : period (d*n)/R ≤ period (c*n)/R :=
    div_le_div_of_nonneg_right (tolerance_anti (Nat.cast_le.mpr (Nat.mul_le_mul_right n le))) pos.le
  unfold coarse at *
  rw [Scale.parent_label small x,Scale.parent_label small y,eq]

theorem coarse_separation (hne : coarse R n c x ≠ coarse R n c y) :
    period (c*n) / R < dist x y := lt_of_not_ge (fun h => hne (Scale.close_label h))

theorem coarse_diameter [Fintype X] (pos : 0 < R) (cap : (Fintype.card X:ℝ) ≤ R)
    (eq : coarse R n c x = coarse R n c y) : dist x y ≤ period (c*n) := by
  have low := div_nonneg (period_pos (c*n)).le pos.le
  exact (Scale.label_diameter low eq).trans ((mul_le_mul_of_nonneg_right cap low).trans_eq
    (mul_div_cancel₀ _ pos.ne'))

theorem scale_room (large : c ≤ n) :
    ((c*n:ℕ):ℝ) ≤ Scale.resolution (Defect.resolution n 0/8) := by
  have x : n ≤ 2^n := (Nat.lt_two_pow_self (n := n)).le
  have power : c*n ≤ 2^(n+n) := by
    rw [pow_add]
    exact Nat.mul_le_mul (large.trans x) x
  have gap : ((n+n:ℕ):ℝ) ≤ Defect.resolution n 0/8 := by
    simp only [Defect.resolution,zero_add,pow_one,Nat.cast_add]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  refine le_trans ?_ (Scale.resolution_mono gap)
  rw [Scale.resolution,Real.rpow_natCast]
  exact_mod_cast power

theorem first_read (large : c ≤ n) :
    c*n ≤ precision (Defect.resolution n 0/2) := by
  refine Nat.le_floor ((scale_room large).trans (Scale.resolution_mono ?_))
  have nn : 0 ≤ Defect.resolution n 0 := by unfold Defect.resolution; positivity
  linarith only [nn]

theorem first_classes (large : c ≤ n) [MetricSpace (Scale.Support S n)]
    (q : Source K) (u : q.A → Scale.Support S n) :
    (classes q u (Defect.resolution n 0 / 8)).refines
      (symbol (coarse ((S.letters.card:ℝ)^n) n c ∘ u)) := by
  have pos : (0:ℝ) < (S.letters.card:ℝ)^n := pow_pos (Nat.cast_pos.mpr S.nonempty.card_pos) _
  have small : Scale.radius ((S.letters.card:ℝ)^n) (Defect.resolution n 0/8) ≤
      period (c*n) / (S.letters.card:ℝ)^n :=
    div_le_div_of_nonneg_right (tolerance_anti (scale_room large)) pos.le
  intro w v h
  change Scale.label _ (u (v 0)) = Scale.label _ (u (w 0)) at h ⊢
  rw [Scale.parent_label small (u (v 0)),Scale.parent_label small (u (w 0)),h]

end DistinctPressure.PacketGain
