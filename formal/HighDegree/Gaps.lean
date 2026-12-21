import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-!
# Gaps between exceptional eigenvalues

For a fixed positive gap k, every pair of hits separated by k gives a
root of a nonzero polynomial of degree at most 2k. Indices are doubled
to work with integral coefficients.
-/

namespace HighDegree.Gaps

open Finset Polynomial

variable {K : Type*} [Field K]

def a (d x : K) := -(x+1)*(4*d-x)
def b (d x : K) := (6*d-x)*(2*d-x-1)

theorem no_neighbor (d x : K) (hn : 2*d*(6*d-1-2*x) ≠ 0) :
    a d x ≠ b d x := by
  intro h
  apply hn
  calc
    _ = b d x - a d x := by unfold a b; ring
    _ = 0 := sub_eq_zero.mpr h.symm

noncomputable section

def left (d : K) (i : ℕ) : K[X] :=
  let y := X + C (2*i : K)
  (-(y+1))*(C (4*d)-y)

def right (d : K) (i : ℕ) : K[X] :=
  let y := X + C (2*i : K)
  (C (6*d)-y)*(C (2*d)-y-1)

def gap (d : K) (k : ℕ) : K[X] :=
  (∏ i ∈ range k, left d i) - ∏ i ∈ range k, right d i

theorem eval_left (d x : K) (i : ℕ) :
    (left d i).eval x = a d (x+2*i) := by simp [left, a]

theorem eval_right (d x : K) (i : ℕ) :
    (right d i).eval x = b d (x+2*i) := by simp [right, b]

theorem gap_degree (d : K) (k : ℕ) : (gap d k).natDegree ≤ 2*k := by
  have bound (f : ℕ → K[X]) (h : ∀ i, (f i).natDegree ≤ 2) :
      (∏ i ∈ range k, f i).natDegree ≤ 2*k := by
    apply (natDegree_prod_le _ _).trans
    simpa [Nat.mul_comm] using sum_le_sum (s := range k) (fun i _ => h i)
  exact (natDegree_sub_le _ _).trans (max_le
    (bound (left d) (fun i => by unfold left; dsimp; compute_degree))
    (bound (right d) (fun i => by unfold right; dsimp; compute_degree)))

theorem gap_ne_zero (d : K) (k : ℕ) (hk : 0 < k)
    (safe : ∀ i < k, b d (-1+2*i) ≠ 0) : gap d k ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval (-1 : K)) h
  have first : (∏ i ∈ range k, a d (-1+2*i)) = 0 :=
    prod_eq_zero (mem_range.mpr hk) (by simp [a])
  have second : (∏ i ∈ range k, b d (-1+2*i)) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun i hi => safe i (mem_range.mp hi))
  simp only [gap, eval_sub, eval_prod, eval_left, eval_right, eval_zero, first, zero_sub,
    neg_eq_zero] at he
  exact second he

theorem pair_root (d x : K) (k : ℕ) (u : ℕ → K)
    (first : u 0 = 1) (last : u k = 1)
    (step : ∀ i < k, u (i+1) * b d (x+2*i) = u i * a d (x+2*i)) :
    (gap d k).IsRoot x := by
  have chain : ∀ n ≤ k, u n * (∏ i ∈ range n, b d (x+2*i)) =
      ∏ i ∈ range n, a d (x+2*i) := by
    intro n hn
    induction n with
    | zero => simp [first]
    | succ n ih =>
      rw [prod_range_succ, prod_range_succ, ← ih (Nat.le_of_succ_le hn)]
      calc
        _ = (u (n+1) * b d (x+2*n)) * (∏ i ∈ range n, b d (x+2*i)) := by ring
        _ = _ := by rw [step n hn]; ring
  have h := chain k le_rfl
  rw [last, one_mul] at h
  simp only [IsRoot, gap, eval_sub, eval_prod, eval_left, eval_right, h, sub_self]

theorem pair_bound (d : K) (k : ℕ) (hk : 0 < k)
    (safe : ∀ i < k, b d (-1+2*i) ≠ 0) (S : Finset K)
    (pairs : ∀ x ∈ S, ∃ u : ℕ → K, u 0 = 1 ∧ u k = 1 ∧
      ∀ i < k, u (i+1) * b d (x+2*i) = u i * a d (x+2*i)) :
    #S ≤ 2*k := by
  apply le_trans _ (gap_degree d k)
  apply card_le_degree_of_subset_roots
  intro x hx
  obtain ⟨u, h0, h1, hs⟩ := pairs x hx
  exact (mem_roots (gap_ne_zero d k hk safe)).mpr (pair_root d x k u h0 h1 hs)

end

end HighDegree.Gaps
