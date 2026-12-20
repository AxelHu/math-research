import MobiusOverlaps.Asymptotics
import MobiusOverlaps.Actual

/-! Equality of entropy rates and weighted pressure limits for
subexponentially many normal factors. All finite alphabets and
fibre masses may vary with the length. -/

noncomputable section
open Real Filter Topology
namespace MobiusOverlaps.Small

variable {X Y : ℕ → Type*} [∀ n, Fintype (Y n)] {N : ℕ → ℕ}

theorem entropy_rate_iff (F : ∀ n, Fibres (X n) (Y n) (N n)) (hN : Subexp N)
    (prob : ∀ n, ∑ y, (F n).grouped y = 1) {s : ℝ} :
    Tendsto (fun n : ℕ => (F n).coarse / n) atTop (𝓝 s) ↔
    Tendsto (fun n : ℕ => (F n).fine / n) atTop (𝓝 s) := by
  exact same_rate hN (c := 1) fun n => by simpa using (F n).entropy (prob n)

theorem pressure_rate_iff [∀ n, Nonempty (Y n)] (F : ∀ n, Fibres (X n) (Y n) (N n))
    (hN : Subexp N) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) {w : ∀ n, Y n → ℝ}
    (hw : ∀ n y, 0 < w n y) {s : ℝ} :
    Tendsto (fun n : ℕ => log ((F n).coarseSum r (w n)) / n) atTop (𝓝 s) ↔
    Tendsto (fun n : ℕ => log ((F n).fineSum r (w n)) / n) atTop (𝓝 s) := by
  refine same_rate hN (c := 1-r) fun n => ?_
  have e := (F n).weighted hr hr' (w := w n) (fun y => (hw n y).le)
  have a : 0 < (F n).coarseSum r (w n) := by
    refine Finset.sum_pos (fun y _ => mul_pos (rpow_pos_of_pos ?_ _) (hw n y)) Finset.univ_nonempty
    exact Finset.sum_pos ((F n).positive y) ((F n).ne y)
  have b : 0 < (N n : ℝ) := by
    obtain ⟨y⟩ := (inferInstance : Nonempty (Y n))
    exact_mod_cast (Finset.card_pos.mpr ((F n).ne y)).trans_le ((F n).size y)
  refine ⟨log_le_log a e.1, (log_le_log (a.trans_le e.1) e.2).trans_eq ?_⟩
  rw [log_mul (by positivity) a.ne',log_rpow b,add_comm]

end MobiusOverlaps.Small
