import CutOverlaps.SpreadEnd

/-! Sharp dependence on the entropy of the observed
value rather than on the sizes of ambient index sets. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Dyadic

variable {E L : Type*} [PseudoMetricSpace E] (a : Dyadic E L) (p : Law E)

def level (n : ℕ) := (2:ℝ)^n * Cell.scatter p (a.cell n)

theorem mean (n : ℕ) :
    a.level p n = ∑ i, p.weight i * a.charge p i n := by
  rw [level,Cell.scatter,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem nonnegative (n : ℕ) : 0 ≤ a.level p n := by
  rw [mean]
  exact sum_nonneg fun i _ => mul_nonneg (p.positive i).le (a.positive p i n)

theorem bound (n : ℕ) : a.level p n ≤ a.D := by
  rw [mean]
  exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (a.single p i n)
    (p.positive i).le).trans_eq (by rw [←sum_mul,p.one,one_mul])

theorem total (T : Finset ℕ) : ∑ n ∈ T, a.level p n ≤ 2*a.D*p.information := by
  simp_rw [a.mean p]
  rw [sum_comm,p.formula,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [←mul_sum,mul_left_comm (2*a.D)]
  exact mul_le_mul_of_nonneg_left (a.pointwise p i T) (p.positive i).le

end CutOverlaps.Dictionary.Dyadic
