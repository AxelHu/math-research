module
public import CommutingLifts.ModularDefectLocked

/-!
# Swapping two shifted frequencies at the first wall
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv Cumulants Cumulants.Alternant

namespace Tableau

variable {n m : ℕ} {lam : Fin m → ℕ}
    {w u : Fin n → Fin m} {σ : Perm (Fin m)}
    {c : Fin n} {a b : Fin m} {S : Finset (Fin n × Fin n)}


theorem prefix_fixed (S : Finset (Fin n × Fin n)) (a b : Fin m) {t : ℕ}
    (ht : t ≤ c.val) (i : Fin m) :
    removed (reflect S w c a b) t i = removed w t i := by
  apply sum_congr rfl
  intro x _
  by_cases hx : x.val < t
  · rw [stay (Or.inl (show x ≤ c by omega))]
  · simp [hx]

theorem Fault.reverse (h : Fault lam w c a b) (S : Finset (Fin n × Fin n)) :
    Fault lam (reflect S w c a b) c a b := by
  refine ⟨?_,(stay (Or.inl le_rfl)).trans h.letter,h.next,?_⟩
  · intro t ht i j hij
    rw [prefix_fixed S a b ht,prefix_fixed S a b ht]
    exact h.prior _ ht i j hij
  · rw [prefix_fixed S a b le_rfl,prefix_fixed S a b le_rfl]
    exact h.equal

theorem shifted_reflection (hs : Forced S w) (h : Fault lam w c a b)
    (hw : Fits lam σ (freq w)) :
    Fits lam (σ * swap a b) (freq (reflect S w c a b)) := by
  intro i
  have adj := h.next
  have hne : a ≠ b := by omega
  have tie := h.equal
  have he := reflect_count hs hne c i
  rw [Perm.mul_apply]
  by_cases hi : i = a
  · subst i
    rw [swap_apply_left] at he ⊢
    simp only [removed_next,h.letter,hne,ite_true,ite_false] at he
    have := hw b
    omega
  by_cases hj : i = b
  · subst i
    rw [swap_apply_right] at he ⊢
    simp only [removed_next,h.letter,hne,ite_true,ite_false] at he
    have := hw a
    omega
  rw [swap_apply_of_ne_of_ne hi hj] at he ⊢
  rw [Nat.add_right_cancel he]
  exact hw i

theorem survivor (h : Good lam w) (hw : Fits lam σ (freq w)) : σ = 1 := by
  have strict : StrictMono σ := by
    intro i j hij
    have := hw i
    have := hw j
    have hle := h n le_rfl i j hij
    rw [removed_full,removed_full] at hle
    omega
  apply Equiv.ext
  intro j
  change σ j = j
  apply (wellFounded_lt (α := Fin m)).induction j
  intro i ih
  have lo : i ≤ σ i := after_prefix le_rfl ih
  have hi : i ≤ σ.symm i := by
    by_contra! e
    exact e.ne ((ih _ e).symm.trans (σ.apply_symm_apply i))
  have hu := strict.monotone hi
  rw [σ.apply_symm_apply] at hu
  exact le_antisymm hu lo

theorem fits_one : Fits lam 1 (freq w) ↔ freq w = lam := by
  constructor
  · intro h
    exact funext fun i => Nat.add_right_cancel (h i)
  · intro h i
    rw [h]
    rfl

end Tableau

end ModularDefect

end
end CommutingLifts
