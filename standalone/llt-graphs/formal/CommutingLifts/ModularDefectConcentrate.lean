module
public import CommutingLifts.ModularDefectColumn
public import CommutingLifts.ModularDefectSeries

/-!
# A whole column of adjacent weight as an affine combination of its first two terms
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants

namespace Board

variable {n m : ℕ}


open Polynomial

def bracket (r : ℕ) : ℤ[X] := ∑ i ∈ range r, X^i

theorem bracket_rec (r : ℕ) : bracket (r+1) = bracket r + X^r :=
  sum_range_succ _ _

theorem bracket_mul (r : ℕ) : bracket r * (X-1) = X^r - 1 := by
  induction r with
  | zero => simp [bracket]
  | succ r ih =>
    rw [bracket_rec,add_mul,ih,pow_succ]
    ring

variable {d : ℕ → ℕ} {J : ℕ} {i j : Fin n}
    {L : Type*} [LinearOrder L]

theorem inv_change (U W : Board (Fin n)) (w : Fin n → L) (r : ℕ)
    (he : ∀ a b, U a b = W a b + if a = i ∧ b = j then r else 0) (h : i < j) :
    U.inversions w = W.inversions w + if w j < w i then r else 0 := by
  have ht (e : Fin n × Fin n) :
      (if e.1 < e.2 ∧ w e.2 < w e.1 then U e.1 e.2 else 0) =
      (if e.1 < e.2 ∧ w e.2 < w e.1 then W e.1 e.2 else 0) +
        if e = (i,j) then (if w j < w i then r else 0) else 0 := by
    rcases e with ⟨a,b⟩
    rw [he]
    simp only [Prod.mk.injEq]
    by_cases e : a = i ∧ b = j
    · obtain ⟨rfl,rfl⟩ := e
      simp only [h, true_and, ite_true]
      split <;> simp
    simp [e]
  unfold inversions
  simp_rw [ht]
  rw [sum_add_distrib]
  simp

variable (d : ℕ → ℕ) (hi : i.val = J) (hj : j.val = J+1)

include hi hj in
theorem compressed (a b : Fin n) :
    stage n d J a b = partialColumn n d (J+1) 0 a b +
      if a = i ∧ b = j then d (J+1) else 0 := by
  by_cases hb : b = j
  · subst b
    simp only [stage,partialColumn,hj,le_refl,ite_true,and_true]
    split_ifs <;> first | rfl | omega
  · have hn : b.val ≠ J+1 := by omega
    have he : (b.val ≤ J+1) ↔ (b.val ≤ J) := by omega
    simp only [stage,partialColumn,hb,and_false,ite_false,add_zero,he,hn]
    by_cases h : b.val = J <;> simp [h]

include hi hj in
theorem one_edge (a b : Fin n) :
    partialColumn n d (J+1) 1 a b = partialColumn n d (J+1) 0 a b +
      if a = i ∧ b = j then 1 else 0 := by
  by_cases hb : b = j
  · subst b
    simp only [partialColumn,hj,le_refl,ite_true,and_true]
    split_ifs <;> first | rfl | omega
  · have hn : b.val ≠ J+1 := by omega
    simp [partialColumn,hb,hn]

theorem compress_word (h : J+1 < n) (w : Fin n → L) :
    (X : ℤ[X])^(stage n d J).inversions w =
    X^(partialColumn n d (J+1) 0).inversions w +
    bracket (d (J+1)) * (X^(partialColumn n d (J+1) 1).inversions w -
      X^(partialColumn n d (J+1) 0).inversions w) := by
  let i : Fin n := ⟨J,by omega⟩
  let j : Fin n := ⟨J+1,h⟩
  have hi : i.val = J := rfl
  have hj : j.val = J+1 := rfl
  have hij : i < j := by omega
  rw [inv_change _ _ _ _ (compressed d hi hj) hij,
      inv_change _ _ _ _ (one_edge d hi hj) hij]
  split
  · rw [pow_add,pow_add,pow_one]
    linear_combination -((X : ℤ[X])^(partialColumn n d (J+1) 0).inversions w) *
      bracket_mul (d (J+1))
  · simp

end Board

end ModularDefect

end
end CommutingLifts
