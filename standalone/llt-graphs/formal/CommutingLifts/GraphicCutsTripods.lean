module
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Six possible transversals in a three-by-three grid
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace GraphicCuts

open Finset
open scoped Classical

namespace Grid

/-- Values indexed by permutations of three objects. The arguments are the
three column indices in order of rows. -/
abbrev Tests := Fin 3 → Fin 3 → Fin 3 → Prop

def count (p q r : Prop) : ℕ :=
  (if p then 1 else 0) + (if q then 1 else 0) + (if r then 1 else 0)

def block (p q r : Prop) : ℕ := if p ∧ q ∧ r then 1 else 0

def closed (p q r : Prop) : Prop := (p → q → r) ∧ (q → r → p) ∧ (r → p → q)

def more (t : Tests) :=
  count (t 0 1 2) (t 1 2 0) (t 2 0 1) + count (t 1 0 2) (t 2 1 0) (t 0 2 1)

def parts (t : Tests) :=
  block (t 0 1 2) (t 1 2 0) (t 2 0 1) + block (t 1 0 2) (t 2 1 0) (t 0 2 1)

def All (t : Tests) : Prop :=
  (t 0 1 2 ∧ t 1 2 0 ∧ t 2 0 1) ∧ (t 1 0 2 ∧ t 2 1 0 ∧ t 0 2 1)

theorem bounds {p q r : Prop} (hc : closed p q r) :
    count p q r ≤ 1 + block p q r + block p q r := by
  by_cases a : p <;> by_cases b : q <;> by_cases c : r <;>
    simp [closed,count,block,a,b,c] at hc ⊢

/-- Six row or column lines and two partitions are always present.
Only a lower bound on the number of further partitions is needed. -/
theorem positive {t : Tests} (he : closed (t 0 1 2) (t 1 2 0) (t 2 0 1))
    (ho : closed (t 1 0 2) (t 2 1 0) (t 0 2 1)) (hm : ¬ All t) :
    6 + more t < 8 + (2 + parts t) := by
  have := bounds he
  have := bounds ho
  unfold more parts
  unfold block at *
  unfold All at hm
  split_ifs at * <;> first | omega | tauto

variable {K : Type*} [Field K]

theorem add_closed {x y z u v w : K} (h : x + y + z = u + v + w) :
    closed (x = u) (y = v) (z = w) := by
  refine ⟨?_,?_,?_⟩ <;> intro a b <;> subst_vars <;> linear_combination h

theorem mul_closed {x y z u v w : K} (a : x ≠ 0) (b : y ≠ 0) (c : z ≠ 0)
    (h : x*y*z = u*v*w) : closed (x = u) (y = v) (z = w) := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl rfl
    exact mul_left_cancel₀ (mul_ne_zero a b) h
  · rintro rfl rfl
    exact mul_right_cancel₀ b (mul_right_cancel₀ c h)
  · rintro rfl rfl
    exact mul_left_cancel₀ a (mul_right_cancel₀ c h)

/-- After rescaling the first two rows by the two interpolation weights,
the third coordinate in each column is their sum. -/
def parallel (x y : Fin 3 → K) : Tests := fun i j k => x i + y j = x k + y k

theorem pencil_missing [CharZero K] {x y : Fin 3 → K} (h : x 0 ≠ x 1) :
    ¬ All (parallel x y) := by
  rintro ⟨⟨a,b,_⟩,⟨c,_,d⟩⟩
  unfold parallel at a b c d
  apply h
  apply mul_left_cancel₀ (show (3:K) ≠ 0 by norm_num)
  linear_combination a - c + d - b

theorem pencil [CharZero K] {x y : Fin 3 → K} (h : x 0 ≠ x 1) :
    6 + more (parallel x y) < 8 + (2 + parts (parallel x y)) := by
  apply positive _ _ (pencil_missing h)
  · apply add_closed
    ring
  · apply add_closed
    ring

/-- In homogeneous coordinates the three diagonal lines of the
quadrangle x y z (x+y+z) = 0 are not concurrent. -/
theorem diagonal [CharZero K] (x y z : K) (h : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    x+y ≠ 0 ∨ y+z ≠ 0 ∨ z+x ≠ 0 := by
  by_contra! h'
  obtain ⟨a,b,c⟩ := h'
  apply h
  refine ⟨?_,?_,?_⟩ <;> apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
  · linear_combination a - b + c
  · linear_combination a + b - c
  · linear_combination b + c - a

end Grid

end GraphicCuts

end
end CommutingLifts
