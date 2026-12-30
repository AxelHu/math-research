module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Integral tables, unit transfers and the quadratic cost
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Rectangles

open Finset

abbrev Table (r c : ℕ) := Fin r → Fin c → ℤ

variable {r c : ℕ} (M : Table r c)

def row (i : Fin r) : ℤ := ∑ j, M i j

def col (j : Fin c) : ℤ := ∑ i, M i j

def positive : Prop := ∀ i j, 0 ≤ M i j

def value (f : Fin r → Fin c → ℤ → ℤ) : ℤ := ∑ i, ∑ j, f i j (M i j)

/-- This is twice the cost, to keep all computations integral. -/
def cost2 : ℤ := value M (fun _ _ x => x * (x - 1))

theorem cost2_nonneg : 0 ≤ cost2 M := by
  unfold cost2 value
  apply sum_nonneg
  intro i _
  apply sum_nonneg
  intro j _
  by_cases h : M i j ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)

def edit (i : Fin r) (j : Fin c) (d : ℤ) : Table r c :=
  fun k v => M k v + if k = i then if v = j then d else 0 else 0

theorem value_edit (i : Fin r) (j : Fin c) (d : ℤ) (f : Fin r → Fin c → ℤ → ℤ) :
    value (edit M i j d) f =
      value M f + (f i j (M i j + d) - f i j (M i j)) := by
  apply sub_eq_iff_eq_add'.mp
  unfold value
  rw [← sum_sub_distrib, sum_eq_single i]
  · rw [← sum_sub_distrib, sum_eq_single j]
    · simp [edit]
    · intro v _ hv
      simp [edit, hv]
    · simp
  · intro k _ hk
    simp [edit, hk]
  · simp

theorem row_edit (i k : Fin r) (j : Fin c) (d : ℤ) :
    row (edit M i j d) k = row M k + if k = i then d else 0 := by
  by_cases h : k = i <;> simp [row, edit, h, sum_add_distrib]

theorem col_edit (i : Fin r) (j v : Fin c) (d : ℤ) :
    col (edit M i j d) v = col M v + if v = j then d else 0 := by
  by_cases h : v = j <;> simp [col, edit, h, sum_add_distrib]


/-- Move one unit from row i to row k in column j. -/
def transfer (i k : Fin r) (j : Fin c) : Table r c :=
  edit (edit M i j (-1)) k j 1

theorem row_transfer (i k p : Fin r) (j : Fin c) :
    row (transfer M i k j) p =
      row M p - (if p = i then 1 else 0) + (if p = k then 1 else 0) := by
  unfold transfer
  rw [row_edit, row_edit]
  split <;> simp [sub_eq_add_neg]

theorem col_transfer (i k : Fin r) (j : Fin c) :
    col (transfer M i k j) = col M := by
  funext v
  unfold transfer
  rw [col_edit, col_edit]
  split <;> simp

theorem unchanged (i k p : Fin r) (j v : Fin c) (h : v ≠ j) :
    transfer M i k j p v = M p v := by
  simp [transfer, edit, h]

theorem positive_transfer {i k : Fin r} {j : Fin c} (h : positive M)
    (hd : M k j < M i j) : positive (transfer M i k j) := by
  intro p v
  have hp := h p v
  have hk := h k j
  by_cases he : v = j
  · subst v
    by_cases hi : p = i
    · subst p
      simp only [transfer, edit, ite_true]
      split <;> omega
    · simp only [transfer, edit, hi, ite_false, ite_true]
      split <;> omega
  · rwa [unchanged M i k p j v he]

theorem cost2_transfer {i k : Fin r} {j : Fin c} (hd : M k j < M i j) :
    cost2 (transfer M i k j) ≤ cost2 M := by
  have h : k ≠ i := by
    rintro rfl
    omega
  unfold cost2 transfer
  rw [value_edit, value_edit]
  simp only [edit, h, ite_false, add_zero]
  nlinarith

def weighted (w : Fin r → Fin c → ℤ) : ℤ := value M (fun i j x => w i j * x)

theorem weighted_nonneg (w : Fin r → Fin c → ℤ) (h : positive M)
    (hw : ∀ i j, 0 ≤ w i j) : 0 ≤ weighted M w := by
  unfold weighted value
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hw i j) (h i j)

theorem weighted_transfer (i k : Fin r) (j : Fin c) (w : Fin r → Fin c → ℤ) :
    weighted (transfer M i k j) w = weighted M w - w i j + w k j := by
  unfold weighted transfer
  rw [value_edit, value_edit]
  ring

theorem total (M : Table r c) : ∑ i, row M i = ∑ j, col M j := by
  unfold row col
  exact sum_comm

end Rectangles

end
end CommutingLifts
