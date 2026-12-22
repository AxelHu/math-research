import EntropySecondOrder.HitMoments

/-!
# A lower bound on the entropy left by deleting the Gaussian
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder.Example
open EntropyIncrements EntropyIncrements.Gauss

namespace Sparse

variable {n : ℕ} (q : Set.Ioo (0:ℝ) 1)

theorem atom_small {a : Labels n} (ha : subTotal univ a ≠ 0) :
    countableAtom (law q n).p (subTotal univ) a ≤ chance q n := by
  classical
  rw [countableAtom,tsum_fintype]
  unfold chance
  refine sum_le_sum fun b _ => ?_
  have hp := (law q n).pos b
  by_cases h : subTotal univ b = subTotal univ a
  · simp [event,h,ha]
  simp only [if_neg h,event]
  split <;> simp [hp.le]

theorem hit_entropy {r : ℝ} (h : n*(q:ℝ) = exp (-r)) (hr : 0 ≤ r) :
    r * (exp (-r) * (1 - exp (-r))) ≤ countableEntropy (law q n).p (subTotal univ) := by
  have ht : HasSum (law q n).p 1 := by
    rw [← (law q n).total]
    exact hasSum_fintype _
  have hb := chance_bound q n
  rw [h] at hb
  refine (mul_le_mul_of_nonneg_left hb.1 hr).trans ?_
  rw [chance,mul_sum,countableEntropy,tsum_fintype]
  refine sum_le_sum fun a _ => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ ((law q n).pos a).le
  have ha := countableAtom_pos _ (subTotal univ) (law q n).pos ht a
  unfold event
  split
  · rw [mul_zero]
    exact neg_nonneg.mpr (log_nonpos ha.le
      (countableAtom_le_one _ (subTotal univ) (law q n).pos ht a))
  · next hz =>
    have hx := log_le_log ha ((atom_small q hz).trans hb.2)
    rw [log_exp] at hx
    rw [mul_one]
    linarith only [hx]

end Sparse
end EntropySecondOrder.Example
