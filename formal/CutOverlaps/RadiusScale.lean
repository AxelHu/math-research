import CutOverlaps.DyadicBalls

/-! Passing from dyadic radii to a genuine limit over every
positive radius tending to zero. -/

noncomputable section
open Set MeasureTheory Filter Topology
namespace CutOverlaps.Ball
open Components Angles Cells Phase

theorem order {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : bits y ≤ bits x ↔ x ≤ y := by
  rw [bits,bits,div_le_div_iff_of_pos_right log_two_pos,neg_le_neg_iff,
    Real.log_le_log_iff hx hy]

theorem bracket (N : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ 0 < bits r ∧ ∃ L : ℕ, N ≤ L ∧
      period (L+1) ≤ r ∧ r ≤ period L ∧ (L:ℝ) ≤ bits r ∧ bits r ≤ L+1 := by
  have tiny : ∀ᶠ r : ℝ in 𝓝[>] 0, r < period (N+1) :=
    (gt_mem_nhds (period_pos (N+1))).filter_mono nhdsWithin_le_nhds
  filter_upwards [tiny,self_mem_nhdsWithin] with r small pos
  change 0 < r at pos
  have big := bit_order pos small.le
  rw [period,bits_tolerance,Nat.cast_succ] at big
  have bp : 0 < bits r := (by positivity : 0 < (N:ℝ)+1).trans_le big
  let L := ⌊bits r⌋₊
  have lo : (L:ℝ) ≤ bits r := Nat.floor_le bp.le
  have hi : bits r ≤ (L:ℝ)+1 := (Nat.lt_floor_add_one (bits r)).le
  refine ⟨pos,bp,L,Nat.le_floor ((le_add_of_nonneg_right zero_le_one).trans big),?_,?_,lo,hi⟩
  · exact (order (period_pos _) pos).mp (by rw [period,bits_tolerance,Nat.cast_succ]; exact hi)
  exact (order pos (period_pos _)).mp (by rw [period,bits_tolerance]; exact lo)

theorem ratio_logs (m r : ℝ) : Real.log m / Real.log r = bits m / bits r := by
  unfold bits
  rw [div_div_div_cancel_right₀ log_two_pos.ne',neg_div_neg_eq]

end CutOverlaps.Ball
