import MobiusOverlaps.CellComparison

/-! Finite table inequality for arbitrary test alphabets. No factor
in the estimate depends on the sizes of V and R. -/

noncomputable section
open Real
namespace MobiusOverlaps.Cuts.Table

variable {U V R : Type*} [Fintype U] [Fintype V] [Fintype R]
  (P Q : Table U V R) {D : ℝ}

def regularCost (D : ℝ) (x : Atom U V R) :=
  D * (P.localInfo x + P.independent x) + D * Q.mass x +
    D * P.rowCost Q x + P.leftCost Q x + P.rightCost Q x

def heavy (D : ℝ) : Finset (Atom U V R) :=
  Finset.univ.filter (fun x => D * P.mass x < Q.mass x)

theorem regular_nonneg (hd : 0 ≤ D) (x : Atom U V R) :
    0 ≤ P.regularCost Q D x := by
  have a := P.shifted_nonneg x
  have b := P.nonneg x
  have c := Q.nonneg x
  have d := P.row_nonneg x.2.2
  have e := Q.row_nonneg x.2.2
  have f := P.left_nonneg x.1 x.2.2
  have g := Q.left_nonneg x.1 x.2.2
  have h := P.right_nonneg x.2.1 x.2.2
  have k := Q.right_nonneg x.2.1 x.2.2
  unfold regularCost rowCost leftCost rightCost
  positivity

theorem regular_sum (hd : 0 ≤ D) :
    ∑ x, P.regularCost Q D x ≤ D * P.cmi + 3 * D + 2 := by
  simp only [regularCost,Finset.sum_add_distrib,←Finset.mul_sum,Q.total]
  unfold cmi
  linarith only [mul_le_mul_of_nonneg_left P.independent_sum hd,
    mul_le_mul_of_nonneg_left (P.row_cost Q) hd,P.left_cost Q,P.right_cost Q]

theorem density_bound [Nonempty U] (hd : 0 ≤ D) :
    Q.cmi ≤ D * P.cmi + 3*D+3 + (∑ x ∈ P.heavy Q D, Q.mass x) * log (width U) := by
  have bound (x : Atom U V R) : Q.localInfo x ≤ P.regularCost Q D x + Q.tailCost x +
      (if D * P.mass x < Q.mass x then Q.mass x else 0) * log (width U) := by
    have a := P.regular_nonneg Q hd x
    have b : 0 ≤ Q.tailCost x := mul_nonneg (Q.nonneg x)
      (div_nonneg (div_nonneg (Q.row_nonneg _) (width_pos U).le) (Q.left_nonneg _ _))
    by_cases e : D * P.mass x < Q.mass x
    · rw [if_pos e]
      have c := Q.discarded_cell x ((mul_nonneg hd (P.nonneg x)).trans_lt e)
      exact c.trans (add_le_add (le_add_of_nonneg_left a) le_rfl)
    rw [if_neg e,zero_mul,add_zero]
    rcases (Q.nonneg x).eq_or_lt with hz|hz
    · rw [localInfo,←hz,zero_mul]
      exact add_nonneg a b
    exact (P.good_cell Q hd x hz (le_of_not_gt e)).trans (le_add_of_nonneg_right b)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_filter]
  refine add_le_add ?_ le_rfl
  linarith only [P.regular_sum Q hd,Q.tail_cost]

theorem heavy_small {C η : ℝ}
    (h : (∑ x ∈ P.heavy Q D, Q.mass x) ≤ C * (∑ x ∈ P.heavy Q D, P.mass x) + η)
    (hd : 2*C ≤ D) : ∑ x ∈ P.heavy Q D, Q.mass x ≤ 2*η := by
  have e : (2*C) * (∑ x ∈ P.heavy Q D, P.mass x) ≤ ∑ x ∈ P.heavy Q D, Q.mass x := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => (mul_le_mul_of_nonneg_right hd (P.nonneg x)).trans
      (Finset.mem_filter.mp hx).2.le
  linarith

end MobiusOverlaps.Cuts.Table
