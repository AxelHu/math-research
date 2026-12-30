module
public import CommutingLifts.PointedBlocksMolien

/-!
# Clearing a family of odd series with a common period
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

def roots (m : ℕ) (l : List K) : Prop := ∀ y ∈ l, y ^ m = 1

def allOne (l : List K) : Prop := ∀ y ∈ l, y = 1

def factors (l : List K) : K[X] := (l.map factor).prod

def fill (m : ℕ) (l : List K) : K[X] := (l.map (geometric m)).prod

theorem fill_cancel {m : ℕ} {l : List K} (hl : roots m l) :
    factors l * fill m l = period m ^ l.length := by
  induction l with
  | nil => simp [factors, fill]
  | cons y l ih =>
    have hy := hl y (List.mem_cons_self ..)
    have h : roots m l := fun t ht => hl _ (List.mem_cons_of_mem y ht)
    simp only [factors, fill, List.map_cons, List.prod_cons, List.length_cons]
    rw [mul_mul_mul_comm, geometric_cancel hy, pow_succ']
    exact congrArg _ (ih h)

theorem fill_value {m : ℕ} {l : List K} (hl : roots m l) :
    eval 1 (fill m l) = if allOne l then (m : K) ^ l.length else 0 := by
  induction l with
  | nil => simp [fill, allOne]
  | cons y l ih =>
    have hy := hl y (List.mem_cons_self ..)
    have h : roots m l := fun t ht => hl _ (List.mem_cons_of_mem y ht)
    have he : allOne (y :: l) ↔ y = 1 ∧ allOne l := by simp [allOne]
    change eval 1 (geometric m y * fill m l) = _
    rw [eval_mul, geometric_value hy, ih h]
    simp only [he]
    by_cases h₁ : y = 1 <;> by_cases h₂ : allOne l <;>
      simp only [h₁, h₂, List.length_cons, pow_succ'] <;> simp

theorem fill_bound (m : ℕ) (l : List K) :
    (fill m l).natDegree ≤ l.length * (m - 1) := by
  induction l with
  | nil => simp [fill]
  | cons y l ih =>
    change (geometric m y * fill m l).natDegree ≤ _
    rw [List.length_cons, Nat.succ_mul, add_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add (geometric_bound m y) ih)

def den (l : List K) := factors (1 :: 1 :: l)

def num (m r : ℕ) (l : List K) :=
  (exterior l).1 * fill m (1 :: 1 :: l) * (period m) ^ (r - (l.length + 1))

theorem clear {m r : ℕ} {l : List K} (hr : l.length + 1 ≤ r) (hl : roots m l) :
    den l * num m r l = period m ^ (r + 1) * (exterior l).1 := by
  have h : roots m (1 :: 1 :: l) := by simp [roots]; exact hl
  have z := fill_cancel h
  have he : (1 :: 1 :: l).length + (r - (l.length + 1)) = r + 1 := by simp; omega
  unfold den num
  calc
    _ = (factors (1 :: 1 :: l) * fill m (1 :: 1 :: l) * period m ^ (r - (l.length + 1))) *
        (exterior l).1 := by ring
    _ = _ := by rw [z, ← pow_add, he]

theorem value {m r : ℕ} {l : List K} (hr : l.length + 1 ≤ r) (hl : roots m l) :
    eval 1 (num m r l) =
      if l.length + 1 = r ∧ allOne l then
        (2 : K) ^ (r - 2) * (m : K) ^ (r + 1) else 0 := by
  have h : roots m (1 :: 1 :: l) := by simp [roots]; exact hl
  have he : allOne (1 :: 1 :: l) ↔ allOne l := by simp [allOne]
  rw [num, eval_mul, eval_pow, period_root]
  rcases hr.eq_or_lt with h' | h'
  · subst r
    rw [Nat.sub_self, pow_zero, mul_one, eval_mul, fill_value h]
    by_cases ha : allOne l
    · simp only [he, ha, ite_true, List.length_cons, exterior_eval l ha,
        and_self, show l.length + 1 - 2 = l.length - 1 by omega]
    · simp [he, ha]
  · rw [zero_pow (Nat.sub_pos_of_lt h').ne', mul_zero, ite_eq_right]
    exact fun hs => h'.ne hs.1

theorem bound {m r : ℕ} (hm : 0 < m) {l : List K} (hr : l.length + 1 ≤ r) :
    (num m r l).natDegree < (r + 1) * m := by
  unfold num
  refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (exterior_bound l).1 (fill_bound m _)))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (period_bound m))))) ?_
  simp only [List.length_cons]
  rw [Nat.mul_sub, mul_one, Nat.sub_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul, one_mul]
  have h₁ : (l.length + 1 + 1) ≤ (l.length + 1 + 1) * m :=
    Nat.le_mul_of_pos_right _ hm
  have h₂ := Nat.mul_le_mul_right m hr
  simp only [Nat.add_mul, one_mul] at h₁ h₂ ⊢
  omega

end Series

end PointedBlocks

end
end CommutingLifts
