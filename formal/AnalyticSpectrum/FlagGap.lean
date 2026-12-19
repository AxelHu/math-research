import AnalyticSpectrum.FlagOptimizer

/-! The deficit from the optimum is an exact sum of divergences.
This controls the full law even when the initial order is zero. -/

noncomputable section

namespace AnalyticSpectrum

open Finset Real

universe u

variable {I : Type u}

/-- Change the coarse reference and retain the fine conditional proportions. -/
theorem KL_lift_change {J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {g : I → J} {p : I → ℝ} {B : J → ℝ} (a : I → ℝ)
    (hp : ∀ i, 0 < p i) (hH : ∀ j, 0 < cell g p j) (hB : ∀ j, 0 < B j) :
    KL a (liftCells g p B) = KL a p - KL (cell g a) (cell g p) + KL (cell g a) B := by
  have hL : ∀ i, 0 < liftCells g p B i :=
    fun i => mul_pos (div_pos (hp i) (hH (g i))) (hB (g i))
  have hs : ∑ i, a i * log (liftCells g p B i) =
      (∑ i, a i * log (p i)) - (∑ j, cell g a j * log (cell g p j)) +
        ∑ j, cell g a j * log (B j) := by
    rw [sum_cells_mul g a (fun j => log (cell g p j)), sum_cells_mul g a (fun j => log (B j)),
      ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [liftCells, log_mul (div_pos (hp i) (hH (g i))).ne' (hB (g i)).ne',
      log_div (hp i).ne' (hH (g i)).ne']
    ring
  rw [KL_expand a hL, KL_expand a hp, KL_expand (cell g a) hH, KL_expand (cell g a) hB, hs]
  ring

namespace LabelFlag

variable {q : ℝ}

/-- Exact nested Gibbs deficit. Neither the finest nor any coarser
competitor is required to be strictly positive. -/
theorem gibbs_gap (f : LabelFlag I q) :
    ∀ [Fintype I] [Nonempty I] {p a : I → ℝ}, (∀ i, 0 < p i) → IsLaw a →
    log (f.partition p) - (f.weighted a - q * KL a p) =
      q * KL a (f.optimizer p) + f.discrepancies a (f.optimizer p) := by
  induction f with
  | @last I q _ _ =>
    intro _ _ p a hp ha
    rw [partition, weighted, optimizer, discrepancies, tilt_gap ha hp q]
    ring
  | @step I J _ _ q r hq hqr g hg tail ih =>
    intro _ hI p a hp ha
    letI : Nonempty J := hI.map g
    have hr : 0 < r := hq.trans_lt hqr
    have hH := powered_cell_pos hg hp q r
    have hB := (tail.optimizer_valid hH).2.2
    have hc := KL_lift_change a (powered_pos hp q r) hH hB
    have hmul := congrArg (fun x : ℝ => r * x) hc
    dsimp only at hmul
    have ht := ih hH (ha.cells g)
    rw [partition, weighted, optimizer, discrepancies, cell_lift hH]
    linarith only [ht, hmul, powered_KL hp a q hr]

variable (f : LabelFlag I q) [Fintype I] [Nonempty I] {p a : I → ℝ}

theorem stability (hp : ∀ i, 0 < p i) (ha : IsLaw a) :
    f.first * KL a (f.optimizer p) ≤ log (f.partition p) - (f.weighted a - q * KL a p) := by
  have hb := (f.optimizer_valid hp).2
  rw [f.gibbs_gap hp ha]
  linarith only [(f.discrepancy_bound ha hb.1 hb.2).2]

end LabelFlag

end AnalyticSpectrum
