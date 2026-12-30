module
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.LinearAlgebra.Finsupp.LSum
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Tactic.Abel

/-!
# The integral Pascal operator and commuting ends
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommutingLeaves

open Finset
open scoped Classical

variable {T : Type*} [AddCommGroup T]

def diagonal (a : ℕ → ℕ → T) (n : ℕ) : T :=
  ∑ i ∈ range (n + 1), n.choose i • a i (n - i)

@[simp] theorem diagonal_zero (a : ℕ → ℕ → T) : diagonal a 0 = a 0 0 := by
  simp [diagonal]

theorem diagonal_step (a : ℕ → ℕ → T) (n : ℕ) :
    diagonal a (n + 1) =
      diagonal (fun i j => a (i + 1) j) n +
      diagonal (fun i j => a i (j + 1)) n := by
  unfold diagonal
  rw [sum_range_succ' _ (n+1), sum_range_succ _ n, sum_range_succ _ n,
      sum_range_succ' _ n]
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_zero, Nat.sub_self, one_smul,
    Nat.succ_sub_succ_eq_sub]
  have h : ∑ i ∈ range n, (n+1).choose (i+1) • a (i+1) (n-i) =
      ∑ i ∈ range n, n.choose i • a (i+1) (n-i) +
      ∑ i ∈ range n, n.choose (i+1) • a (i+1) (n-(i+1)+1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have him := mem_range.mp hi
    rw [Nat.choose_succ_succ, add_smul, show n-(i+1)+1 = n-i by omega]
  rw [h]
  abel

theorem diagonal_map {S : Type*} [AddCommGroup S] (f : T →+ S)
    (a : ℕ → ℕ → T) (n : ℕ) :
    f (diagonal a n) = diagonal (fun i j => f (a i j)) n := by
  simp [diagonal, map_sum]

structure Admissible (a : ℕ → ℕ → T) : Prop where
  left (j : ℕ) : a 0 j = 0
  right (i : ℕ) : a i 0 = 0
  relations (n : ℕ) : diagonal a n = 0

variable {L : Type*} [LieRing L]

def raised (x a : L) : ℕ → L
  | 0 => a
  | n+1 => ⁅x, raised x a n⁆

theorem raised_bracket (x a b : L) (n : ℕ) :
    raised x ⁅a,b⁆ n = diagonal (fun i j => ⁅raised x a i, raised x b j⁆) n := by
  induction n with
  | zero => simp [raised]
  | succ n ih =>
    let f : L →+ L := ⟨⟨fun y => ⁅x,y⁆, lie_zero x⟩, fun y z => lie_add x y z⟩
    rw [raised, ih, diagonal_step]
    change f (diagonal _ n) = _
    rw [diagonal_map]
    unfold diagonal
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change n.choose i • ⁅x, ⁅raised x a i, raised x b (n-i)⁆⁆ = _
    rw [leibniz_lie, smul_add]
    rfl

@[simp] theorem raised_zero (x : L) (n : ℕ) : raised x 0 n = 0 := by
  induction n <;> simp_all [raised]

end CommutingLeaves

end
end CommutingLifts
