import SemigroupLimits.RatioCover
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Two direct rows and two conjugate rows

A label fixes a single reduced word. Its entries carry the sign of
the row, so a relation between four labels gives a genuine zero sum.
-/

namespace SemigroupLimits.FourRows

noncomputable section
open Finset

variable {n : ℕ} {B : Type*} {k : B → ℤ}
  {word : B → Fin n → ℤ} {S : Set ℤ}

def owner (p : Fin (4*n)) : Fin 4 := (finProdFinEquiv.symm p : Fin 4 × Fin n).1
def slot (p : Fin (4*n)) : Fin n := (finProdFinEquiv.symm p : Fin 4 × Fin n).2

@[simp] theorem owner_pair (i : Fin 4) (j : Fin n) : owner (finProdFinEquiv (i,j)) = i := by
  simp [owner]

@[simp] theorem slot_pair (i : Fin 4) (j : Fin n) : slot (finProdFinEquiv (i,j)) = j := by
  simp [slot]

def sign (i : Fin 4) : ℤ := if i.val < 2 then 1 else -1

theorem sign_ne (i : Fin 4) : sign i ≠ 0 := by
  unfold sign
  split <;> decide

def entry (word : B → Fin n → ℤ) (b : B) (p : Fin (4*n)) : ℤ :=
  sign (owner p) * word b (slot p)

theorem available (p : Fin (4*n)) : ∃ q : Fin (4*n), owner p ≠ owner q := by
  by_cases h : owner p = 0
  · exact ⟨finProdFinEquiv ((1 : Fin 4), slot p), by rw [h, owner_pair]; decide⟩
  · exact ⟨finProdFinEquiv ((0 : Fin 4), slot p), by rw [owner_pair]; exact h⟩

theorem entry_mem (hS : ∀ x ∈ S, -x ∈ S) (h : ∀ b j, word b j ∈ S)
    (b : B) (p : Fin (4*n)) : entry word b p ∈ S := by
  rw [entry, sign]
  split
  · simpa using h b (slot p)
  · simpa using hS _ (h b (slot p))

theorem separate (hk : Function.Injective k) (hs : ∀ b, ∑ j, word b j = k b) :
    Separates owner (entry word) := by
  intro i b c h
  apply hk
  rw [← hs, ← hs]
  apply sum_congr rfl
  intro j _
  have hh := h _ (owner_pair i j)
  simp only [entry, owner_pair, slot_pair] at hh
  exact mul_left_cancel₀ (sign_ne i) hh

theorem reduced (hr : ∀ b, Reduced (word b)) : RowReduced owner (entry word) := by
  intro i b s ho hz p hp
  have hinj : Set.InjOn slot (↑s : Set (Fin (4*n))) := by
    intro u hu v hv huv
    apply (finProdFinEquiv (m := 4) (n := n)).symm.injective
    exact Prod.ext ((ho u hu).trans (ho v hv).symm) huv
  have hid : ∑ q ∈ s, entry word b q = sign i * ∑ j ∈ s.image slot, word b j := by
    rw [sum_image hinj, mul_sum]
    apply sum_congr rfl
    intro q hq
    rw [entry, ho q hq]
  rw [hid] at hz
  have hs := (mul_eq_zero.mp hz).resolve_left (sign_ne _)
  have hp0 := hr b _ hs (slot p) (mem_image_of_mem slot hp)
  rw [entry, hp0, mul_zero]

theorem quartet_sum (hs : ∀ b, ∑ j, word b j = k b) (v : Fin 4 → B) (hv : quartet k v) :
    ∑ p, entry word (v (owner p)) p = 0 := by
  rw [← (finProdFinEquiv (m := 4) (n := n)).sum_comp, Fintype.sum_prod_type]
  simp only [entry, owner_pair, slot_pair, ← mul_sum, hs, Fin.sum_univ_four]
  change 1 * k (v 0) + 1 * k (v 1) + -1 * k (v 2) + -1 * k (v 3) = 0
  unfold quartet at hv
  linarith

end
end SemigroupLimits.FourRows
