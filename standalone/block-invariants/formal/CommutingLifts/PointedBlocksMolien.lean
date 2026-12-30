module
public import CommutingLifts.PointedBlocksSupport
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Tactic.Ring

/-!
# Odd exterior coefficients and the denominator of a single character term
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PointedBlocks

open Finset
open scoped Classical

namespace Series

open Polynomial

variable {K : Type*} [Field K]

/-- The two components are the even and the odd exterior characters in half degrees. -/
def exterior : List K → K[X] × K[X]
  | [] => (1, 0)
  | y :: l =>
    let (e, o) := exterior l
    (e + C y * X * o, o + C y * e)

theorem exterior_bound (l : List K) :
    (exterior l).1.natDegree ≤ l.length ∧ (exterior l).2.natDegree ≤ l.length := by
  induction l with
  | nil => simp [exterior]
  | cons y l ih =>
    simp only [exterior, List.length_cons]
    have hx : (C y * X).natDegree ≤ 1 := by
      simpa only [natDegree_C, zero_add, natDegree_X] using
        (natDegree_mul_le (p := C y) (q := X))
    constructor
    · refine natDegree_add_le_of_degree_le (by omega) (natDegree_mul_le.trans ?_)
      omega
    · refine natDegree_add_le_of_degree_le (by omega) (natDegree_mul_le.trans ?_)
      rw [natDegree_C]
      omega

theorem exterior_split (l : List K) (t : K) :
    eval (t^2) (exterior l).1 + t * eval (t^2) (exterior l).2 =
      (l.map (fun y => 1 + y * t)).prod := by
  induction l with
  | nil => simp [exterior]
  | cons y l ih =>
    simp only [exterior, eval_add, eval_mul, eval_X, eval_C, List.map_cons, List.prod_cons]
    rw [← ih]
    ring

theorem exterior_eval (l : List K) (h : ∀ y ∈ l, y = 1) :
    eval 1 (exterior l).1 = (2 : K) ^ (l.length - 1) := by
  cases l with
  | nil => simp [exterior]
  | cons y l =>
    have he := exterior_split l 1
    have hy : y = 1 := h y (List.mem_cons_self ..)
    have he' : l.map (fun y => 1 + y * (1 : K)) = List.replicate l.length (2 : K) := by
      calc
        _ = l.map (fun _ => (2 : K)) := by
          refine List.map_congr_left fun b hb => ?_
          rw [h b (List.mem_cons_of_mem _ hb)]
          ring
        _ = _ := by simp
    rw [he', List.prod_replicate] at he
    simpa [exterior, hy] using he

def period (m : ℕ) : K[X] := 1 - X ^ m

def factor (y : K) : K[X] := 1 - C y * X

def geometric (m : ℕ) (y : K) : K[X] := ∑ i ∈ range m, (C y * X) ^ i

theorem geometric_cancel {m : ℕ} {y : K} (hy : y ^ m = 1) :
    factor y * geometric m y = period m := by
  have h (z : K[X]) (n : ℕ) : (1 - z) * (∑ i ∈ range n, z ^ i) = 1 - z ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  rw [geometric, factor, h, mul_pow, ← map_pow, hy, map_one, one_mul, period]

theorem geometric_value {m : ℕ} {y : K} (hy : y ^ m = 1) :
    eval 1 (geometric m y) = if y = 1 then (m : K) else 0 := by
  by_cases h : y = 1
  · simp [geometric, h, eval_finsetSum]
  · have hc := congrArg (eval 1) (geometric_cancel hy)
    simp only [eval_mul, factor, period, eval_sub, eval_pow, eval_one, eval_X, eval_C,
      mul_one, one_pow, sub_self] at hc
    rw [ite_eq_right h]
    exact (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr (Ne.symm h))

theorem geometric_bound (m : ℕ) (y : K) :
    (geometric m y).natDegree ≤ m - 1 := by
  unfold geometric
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, Nat.add_sub_cancel]
    refine natDegree_add_le_of_degree_le (by omega) (natDegree_pow_le.trans ?_)
    have hx : (C y * X).natDegree ≤ 1 := by
      simpa only [natDegree_C, zero_add, natDegree_X] using
        (natDegree_mul_le (p := C y) (q := X))
    simpa only [mul_one] using Nat.mul_le_mul_left m hx

theorem period_bound (m : ℕ) : (period m : K[X]).natDegree ≤ m := by
  refine (natDegree_sub_le _ _).trans ?_
  simp

theorem period_root (m : ℕ) : eval 1 (period m : K[X]) = 0 := by
  simp [period]

end Series

end PointedBlocks

end
end CommutingLifts
