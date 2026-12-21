import ReflectedPins.PriceGrid

/-! The last three quarters of the marked rows can spend at most their total envelope budget. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

open Threshold

variable {n p b u v a j N K : ℕ} {q E δ ε T : ℝ} (R : Rows n p q E)

variable {d w : ℝ}


def lastRows := recent R.S (quota R.S.card)

def score (b u i : ℕ) := if u < b then tick q (R.c b u) i else 0
def income (i : ℕ) := ∑ u ∈ R.S, ∑ b ∈ R.lastRows, R.score b u i

theorem lastRows_sub : R.lastRows ⊆ R.S := filter_subset _ _
theorem lastRows_card : R.lastRows.card = quota R.S.card := recent_card R.S (quota_le _)

theorem score_nn (b u i : ℕ) : 0 ≤ R.score b u i := by
  unfold score
  split
  · exact tick_nn _ _ _
  · exact le_rfl

theorem score_cost (b u : ℕ) :
    q*3/256*(∑ i ∈ range 64, R.score b u i) ≤ (if u < b then R.c b u else 0) := by
  by_cases h : u < b
  · simp only [score,if_pos h]
    exact price_all R.qpos (R.nonneg _)
  · simp [score,h]

theorem row_payment (hb : b ∈ R.S) :
    q*3/256*(∑ i ∈ range 64, ∑ u ∈ R.S, R.score b u i) ≤ R.top n+E := by
  rw [sum_comm,mul_sum]
  apply le_trans (sum_le_sum fun u _ => R.score_cost b u)
  rw [←sum_filter]
  apply (R.pay_centres hb).trans
  exact add_le_add (R.rising (Nat.le_of_succ_le (R.support_limit hb))) le_rfl

theorem total_payment :
    q*3/256*(∑ i ∈ range 64, R.income i) ≤
      3*(R.S.card:ℝ)/4*R.top n+R.top n+(R.S.card:ℝ)*E := by
  have h := sum_le_sum (s:=R.lastRows) (fun b hb => R.row_payment (R.lastRows_sub hb))
  rw [←mul_sum,sum_comm,sum_const,nsmul_eq_mul,lastRows_card] at h
  have he : ∀ i : ℕ, R.income i = ∑ b ∈ R.lastRows, ∑ u ∈ R.S, R.score b u i :=
    fun i => sum_comm
  simp only [he]
  apply h.trans
  linarith only [mul_le_mul_of_nonneg_right (quota_upper R.S.card) (R.top_nonneg n),
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (quota_le R.S.card) :
      (quota R.S.card:ℝ) ≤ R.S.card) R.pos.le]

end Rows

end ReflectedPins
