module
public import CommutingLifts.SelectionSplit
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-!
# Energy coordinates and the diagonal inversion statistic
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset
open Fin.Embedding

variable {n l d e : ℕ}

abbrev Powers (n : ℕ) := Fin n → ℕ

def weight (x : Powers n) := ∑ i, x i

def compositions (n d : ℕ) := Finset.Nat.antidiagonalTuple n d

@[simp] theorem mem_compositions {x : Powers n} :
    x ∈ compositions n d ↔ weight x = d := Finset.Nat.mem_antidiagonalTuple

theorem weight_add (x y : Powers n) : weight (x+y) = weight x + weight y := by
  simp only [weight, Pi.add_apply, sum_add_distrib]

/-- Add k to one coordinate, keeping the remaining coordinates fixed. -/
def raiseAt (x : Powers n) (i : Fin n) (k : ℕ) : Powers n :=
  fun j => x j + if j = i then k else 0

@[simp] theorem raise_here (x : Powers n) (i : Fin n) (k : ℕ) :
    raiseAt x i k i = x i + k := by simp [raiseAt]

@[simp] theorem raise_there {i j : Fin n} (h : j ≠ i) (x : Powers n) (k : ℕ) :
    raiseAt x i k j = x j := by simp [raiseAt, h]

theorem weight_raise (x : Powers n) (i : Fin n) (k : ℕ) :
    weight (raiseAt x i k) = weight x + k := by
  simp [weight, raiseAt, sum_add_distrib]

def height (x : Powers n) (i : Fin n) := n * x i + i.val

theorem height_mod (x : Powers n) (i : Fin n) : height x i % n = i.val := by
  rw [height, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]

theorem height_injective (x : Powers n) : Function.Injective (height x) := by
  intro i j h
  apply Fin.ext
  rw [← height_mod x i, ← height_mod x j, h]

theorem height_raise (x : Powers n) (i : Fin n) :
    height (raiseAt x i 1) i = height x i + n := by
  simp only [height, raise_here, Nat.mul_add, Nat.mul_one]
  omega

theorem height_neq_end (x : Powers n) (i j : Fin n) :
    height x i ≠ height x j + n := by
  intro h
  have h' : i = j := by
    apply Fin.ext
    rw [← height_mod x i, ← height_mod x j, h, Nat.add_mod_right]
  subst j
  have := i.isLt
  omega

theorem height_small (x : Powers n) (i : Fin n) : height x i < n ↔ x i = 0 := by
  unfold height
  constructor
  · intro h
    by_contra hx
    have hh := Nat.mul_le_mul_left n (show 1 ≤ x i by omega)
    omega
  · intro h
    simp [h]

/-- Each scored pair is oriented from lower to higher initial height. -/
def edge (x : Powers n) (w : Word n l) (i j : Fin n) : Prop :=
  height x i < height x j ∧ height x j < height x i + n ∧ priority w j < priority w i

instance edgeDecidable (x : Powers n) (w : Word n l) (i j : Fin n) :
    Decidable (edge x w i j) := by unfold edge; infer_instance

def score (x : Powers n) (w : Word n l) : ℕ :=
  ∑ i, ∑ j, if edge x w i j then 1 else 0

def starts (s : Finset (Fin n)) (x : Powers n) (i : Fin n) :=
  (s.filter fun j => height x j < height x i ∧ height x i < height x j + n).card

def ends (s : Finset (Fin n)) (x : Powers n) (i : Fin n) :=
  (s.filter fun j => height x i < height x j ∧ height x j < height x i + n).card

def zerosAt (x : Powers n) (w : Word n l) :=
  (free w).filter fun i => x i = 0

end Plane

end
end CommutingLifts
