import CutOverlaps.RungBound

/-! Under the conditional law in a grid cell, either
draw has the original marginal after averaging. The
charges are therefore evaluated on individual samples. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Transfer

variable {E L : Type*} [PseudoMetricSpace E] (p : Law E) (f : E → L)

omit [PseudoMetricSpace E] in
theorem average_mul (z : E) (r : ℝ) (g : E → ℝ) :
    Cell.average p f (fun x => r*g x) z = r*Cell.average p f g z := by
  rw [Cell.average,Cell.average,←mul_div_assoc,mul_sum]
  exact congrArg (· / Cell.size p f z) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem scatter (r : ℝ) (g : E → ℝ)
    (bound : ∀ i j, f (p.value i) = f (p.value j) →
      r*dist (p.value i) (p.value j) ≤ g (p.value i) + g (p.value j)) :
    r*Cell.scatter p f ≤ 2*∑ i, p.weight i*g (p.value i) := by
  have h (i : Fin p.size) : r*Cell.moment p f (p.value i) ≤
      g (p.value i) + Cell.average p f g (p.value i) := by
    have le := Cell.compare p f i (fun z => r*dist (p.value i) z)
      (fun z => g (p.value i)+g z) (fun j eq => bound i j eq.symm)
    rw [average_mul,Cell.add,Cell.constant] at le
    exact le
  rw [Cell.scatter,mul_sum]
  simp_rw [mul_left_comm r (p.weight _)]
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.positive i).le).trans_eq ?_
  simp only [mul_add,sum_add_distrib,Cell.tower,two_mul]

end CutOverlaps.Dictionary.Transfer
