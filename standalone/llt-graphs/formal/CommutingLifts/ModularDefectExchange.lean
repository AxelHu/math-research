module
public import CommutingLifts.ModularDefectPatterns

/-!
# Exchanging labels three and four preserves the two cancelling families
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


variable (H : 4 ≤ n)

def begins (w : Fin n → Fin m) (a b : ℕ) : Prop :=
  (w (x₀ H)).val = 0 ∧ (w (x₁ H)).val = 1 ∧ (w (x₂ H)).val = a ∧ (w (x₃ H)).val = b

def turn (w : Fin n → Fin m) := w ∘ swap (x₂ H) (x₃ H)

theorem turn_twice (w : Fin n → Fin m) : turn H (turn H w) = w :=
  funext fun i => congrArg w (swap_apply_self _ _ i)

theorem turn_begins {a b : ℕ} (g : begins H w a b) : begins H (turn H w) b a := by
  have h₀₂ : x₀ H ≠ x₂ H := by simp [x₀,x₂]
  have h₀₃ : x₀ H ≠ x₃ H := by simp [x₀,x₃]
  have h₁₂ : x₁ H ≠ x₂ H := by simp [x₁,x₂]
  have h₁₃ : x₁ H ≠ x₃ H := by simp [x₁,x₃]
  simp only [begins,turn,Function.comp_apply,swap_apply_of_ne_of_ne h₀₂ h₀₃,
    swap_apply_of_ne_of_ne h₁₂ h₁₃,swap_apply_left,swap_apply_right]
  exact ⟨g.1,g.2.1,g.2.2.2,g.2.2.1⟩

theorem turn_prefix (w : Fin n → Fin m) {t : ℕ} (ht : t ≠ 3) :
    removed (turn H w) t = removed w t := by
  funext i
  unfold removed
  apply Fintype.sum_equiv (swap (x₂ H) (x₃ H))
  intro x
  have e : (swap (x₂ H) (x₃ H) x).val < t ↔ x.val < t := by
    have e₂ : (x₂ H).val = 2 := rfl
    have e₃ : (x₃ H).val = 3 := rfl
    rw [swap_apply_def]
    split <;> first | omega | split <;> omega
  exact if_congr (and_congr e.symm Iff.rfl) rfl rfl

theorem ballot_three {a b : ℕ} (g : begins H w a b) (ha : a = 0 ∨ a = 2) :
    Antitone (removed w 3) := by
  intro i j hij
  rw [count_three H,count_three H]
  obtain ⟨e,f,k,_⟩ := g
  split_ifs <;> omega

theorem turn_ballot {a b : ℕ} (g : begins H w a b) (hb : b = 0 ∨ b = 2)
    (h : Ballot lam w) : Ballot lam (turn H w) := by
  refine ⟨(freq_perm _ _).trans h.1,?_⟩
  intro t ht
  by_cases he : t = 3
  · subst t
    exact ballot_three H (turn_begins H g) hb
  rw [turn_prefix H w he]
  exact h.2 t ht

def initialWords (lam : Fin m → ℕ) (a b : ℕ) :=
  univ.filter fun w : Fin n → Fin m => Ballot lam w ∧ begins H w a b

theorem exchange_count (lam : Fin m → ℕ) :
    (initialWords H lam 0 2).card = (initialWords H lam 2 0).card := by
  refine card_bij (fun w _ => turn H w) ?_ ?_ ?_
  · intro w hw
    obtain ⟨h,g⟩ := (mem_filter.mp hw).2
    exact mem_filter.mpr ⟨mem_univ _,turn_ballot H g (Or.inr rfl) h,turn_begins H g⟩
  · intro w _ u _ he
    simpa only [turn_twice] using congrArg (turn H) he
  · intro w hw
    obtain ⟨h,g⟩ := (mem_filter.mp hw).2
    exact ⟨turn H w,mem_filter.mpr ⟨mem_univ _,turn_ballot H g (Or.inl rfl) h,
      turn_begins H g⟩,turn_twice H w⟩

end Tableau

end ModularDefect

end
end CommutingLifts
