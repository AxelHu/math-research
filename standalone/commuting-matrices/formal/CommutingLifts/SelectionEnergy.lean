module
public import CommutingLifts.SelectionWeight
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.Linarith

/-!
# Why the scored comparisons force an earlier position
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset
open Fin.Embedding

variable {n l d e : ℕ}

/-- Two x-exponent vectors become equal after merging the same two points. -/
def Merge (x y : Powers n) (i j : Fin n) : Prop :=
  (∀ k, k ≠ i → k ≠ j → x k = y k) ∧ x i + x j = y i + y j

theorem Merge.refl (x : Powers n) (i j : Fin n) : Merge x x i j :=
  ⟨fun _ _ _ => rfl, rfl⟩

def energy (x : Powers n) := ∑ i, (height x i)^2

def moment (x : Powers n) (w : Word n l) := ∑ i, height x i * priority w i

def level (x : Powers n) (w : Word n l) := toLex (energy x, moment x w)

/-- We only need to compare positions related by a two-point operation.
Incomparable positions with equal key are harmless. -/
theorem sum_pair_lt {i j : Fin n} (hij : i ≠ j) (f g : Fin n → ℕ)
    (ho : ∀ k, k ≠ i → k ≠ j → f k = g k)
    (hl : f i + f j < g i + g j) : ∑ k, f k < ∑ k, g k := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  have he : ∑ k ∈ (univ.erase i).erase j, f k = ∑ k ∈ (univ.erase i).erase j, g k :=
    sum_congr rfl fun k hk => ho k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1
  rw [← add_sum_erase _ f (mem_univ i), ← add_sum_erase _ g (mem_univ i),
    ← add_sum_erase _ f hj, ← add_sum_erase _ g hj, he]
  omega

private theorem squares {a b c d : ℕ} (h : a+b = c+d) (ha : a < c) (hb : b < c) :
    a^2 + b^2 < c^2 + d^2 := by
  have hu : 0 < ((c : ℤ) - a) * (c - b) :=
    mul_pos (by omega) (by omega)
  have he : (d : ℤ) = a + (b : ℤ) - c := by omega
  have ht : (a : ℤ)^2 + (b : ℤ)^2 < (c : ℤ)^2 + (d : ℤ)^2 := by
    rw [he]
    nlinarith
  exact_mod_cast ht

private theorem close_energy {x y : Powers n} {i j : Fin n}
    (hi : height x i < height x j) (hj : height x j < height x i + n)
    (h : Merge x y i j) (hne : x ≠ y) : energy x < energy y := by
  have hij : i ≠ j := by rintro rfl; omega
  apply sum_pair_lt hij
  · intro k hki hkj
    simp only [height, h.1 k hki hkj]
  have hs : height x i + height x j = height y i + height y j := by
    have hu := congrArg (n * ·) h.2
    simp only [Nat.mul_add] at hu
    unfold height
    omega
  have hx : x i ≠ y i := by
    intro he
    apply hne
    have h' := h.2
    funext k
    by_cases hki : k = i
    · rwa [hki]
    by_cases hkj : k = j
    · rw [hkj]; omega
    exact h.1 k hki hkj
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hh := Nat.mul_le_mul_left n (show x i + 1 ≤ y i from hlt)
    have hp : height x i + n ≤ height y i := by
      unfold height
      rw [Nat.mul_succ] at hh
      omega
    exact squares hs (by omega) (by omega)
  · have hu := h.2
    have hh := Nat.mul_le_mul_left n (show x j + 1 ≤ y j by omega)
    rw [Nat.mul_succ] at hh
    have hp : height x j + n ≤ height y j := by unfold height; omega
    rw [Nat.add_comm (height y i ^ 2)]
    exact squares (hs.trans (Nat.add_comm _ _)) (by omega) (by omega)

theorem edge_earlier {x y : Powers n} {i j : Fin n} {w : Word n l}
    (he : edge x w i j) (h : Merge x y i j) (hne : x ≠ y) (v : Word n l) :
    level x w < level y v := by
  exact Prod.Lex.left _ _ (close_energy he.1 he.2.1 h hne)

theorem edge_flipped {x : Powers n} {i j : Fin n} {w : Word n l}
    (he : edge x w i j) : level x w < level x (flipWord w i j) := by
  apply Prod.Lex.right
  have hij : i ≠ j := by rintro rfl; exact (lt_irrefl _ he.1)
  unfold moment
  apply sum_pair_lt hij
  · intro k hki hkj
    rw [priority_flip, Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [priority_flip, priority_flip, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hp : 0 < ((height x j : ℤ) - height x i) * ((priority w i : ℤ) - priority w j) :=
    mul_pos (by have := he.1; omega) (by have := he.2.2; omega)
  have h : (height x i : ℤ) * priority w i + (height x j : ℤ) * priority w j <
      (height x i : ℤ) * priority w j + (height x j : ℤ) * priority w i := by nlinarith
  exact_mod_cast h

end Plane

end
end CommutingLifts
