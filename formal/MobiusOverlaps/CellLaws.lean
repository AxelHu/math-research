import MobiusOverlaps.Cells
import MobiusOverlaps.PowerRefinement

/-! Upper bounds on point-set, Shannon and low-order cell data.
A law can have arbitrary positive weights on any nonempty subset
of the occupied cells. No self-similarity of the law is needed. -/

noncomputable section
open Real Filter Topology
namespace MobiusOverlaps.Example

structure CellLaw (k : ℕ) where
  support : Finset Cell
  p : Cell → ℝ
  ne : support.Nonempty
  pos : ∀ a ∈ support, 0 < p a
  total : ∑ a ∈ support, p a = 1
  occupied : ↑support ⊆ grid k '' compactSet

def ceilingCost (k : ℕ) : ℝ := log 10 + (k * log 2)*(exponent:ℝ)

theorem count_cost (k : ℕ) :
    log ((5 * 2^(depth k) : ℕ) : ℝ) ≤ ceilingCost k := by
  push_cast
  rw [log_mul (by norm_num) (by positivity),log_pow,ceilingCost,
    show (10 : ℝ) = 5*2 by norm_num,log_mul (by norm_num) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right (depth_bound k) log_two_pos.le]

namespace CellLaw

variable {k : ℕ} (P : CellLaw k)

theorem support_bound : P.support.card ≤ 5 * 2^depth k := by
  have fin : (grid k '' compactSet).Finite :=
    (candidates k).finite_toSet.subset (candidates_cover k)
  rw [←Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard P.occupied fin).trans (cell_count k)

def shannon := ∑ x ∈ P.support, Small.info (P.p x)

def renyi (r : ℝ) := log (∑ x ∈ P.support, P.p x ^ r) / (1-r)

theorem shannon_bound : P.shannon ≤ ceilingCost k := by
  have h := (Small.info_refine P.ne P.pos P.support_bound).2
  rw [P.total,Small.info,log_one,mul_zero,neg_zero,zero_add,one_mul] at h
  exact h.trans (count_cost k)

theorem renyi_bound {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) : P.renyi r ≤ ceilingCost k := by
  have h := (Small.power_refine P.ne P.pos P.support_bound hr hr'.le).2
  rw [P.total,one_rpow,mul_one] at h
  have a : 0 < ∑ x ∈ P.support, P.p x ^ r :=
    Finset.sum_pos (fun x hx => rpow_pos_of_pos (P.pos x hx) _) P.ne
  have b := log_le_log a h
  rw [log_rpow (by positivity),mul_comm] at b
  exact (div_le_iff₀ (sub_pos.mpr hr')).mpr
    (b.trans (mul_le_mul_of_nonneg_right (count_cost k) (sub_pos.mpr hr').le))

end CellLaw
end MobiusOverlaps.Example
