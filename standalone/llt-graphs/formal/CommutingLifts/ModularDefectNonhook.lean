module
public import CommutingLifts.ModularDefectExtend
public import CommutingLifts.ModularDefectSquare

/-!
# All and only the nonhooks detect a four-letter witness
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


/-- The partition contains the square (2,2). -/
def Nonhook (lam : Fin m → ℕ) := ∃ i : Fin m, i.val = 1 ∧ 2 ≤ lam i

theorem four_le (ha : Antitone lam) (sz : ∑ i, lam i = n) (h : Nonhook lam) :
    4 ≤ n := by
  obtain ⟨i,ei,hi⟩ := h
  let j : Fin m := ⟨0,by omega⟩
  have ej : j.val = 0 := rfl
  have := ha (show j ≤ i by omega)
  have hle : ∑ x ∈ ({j,i} : Finset (Fin m)), lam x ≤ ∑ x, lam x :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_pair (show j ≠ i by omega),sz] at hle
  omega

theorem contains_square {H : 4 ≤ n} (h : Ballot lam w) (g : begins H w 0 1) :
    Nonhook lam := by
  obtain ⟨e,f,k,l⟩ := g
  refine ⟨w (x₁ H),f,?_⟩
  have he := monotone_count w (w (x₁ H)) H
  simp only [removed_full,h.1,count_four H] at he
  split_ifs at he <;> omega

theorem start_shape {H : 4 ≤ n} (ha : Antitone lam) (g : begins H w 0 1)
    (hle : 2 ≤ lam (w (x₁ H))) : Prefix lam w 4 := by
  obtain ⟨e,f,k,l⟩ := g
  have h₂ : w (x₂ H) = w (x₀ H) := by omega
  have h₃ : w (x₃ H) = w (x₁ H) := by omega
  constructor
  · intro t ht i j hij
    rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 by omega) with rfl|rfl|rfl|rfl|rfl
    · simp [removed_zero]
    · rw [count_one H,count_one H]
      split_ifs <;> omega
    · rw [count_two H,count_two H]
      split_ifs <;> omega
    · exact ballot_three H ⟨e,f,k,l⟩ (Or.inl rfl) hij
    · rw [count_four H,count_four H,h₂,h₃]
      split_ifs <;> omega
  intro i
  rw [count_four H,h₂,h₃]
  have := ha (show w (x₀ H) ≤ w (x₁ H) by omega)
  by_cases e₀ : w (x₀ H) = i
  · subst i
    simp [show w (x₁ H) ≠ w (x₀ H) by omega]
    omega
  by_cases e₁ : w (x₁ H) = i
  · subst i
    simpa [e₀] using hle
  simp [e₀,e₁]

theorem extend_square (ha : Antitone lam) (sz : ∑ i, lam i = n) (H : 4 ≤ n)
    (h : Nonhook lam) : (initialWords H lam 0 1).Nonempty := by
  obtain ⟨i,ei,hi⟩ := h
  let j : Fin m := ⟨0,by omega⟩
  let w := fun x : Fin n => if x.val = 0 ∨ x.val = 2 then j else i
  have g : begins H w 0 1 := by simp [begins,w,x₀,x₁,x₂,x₃,j,ei]
  have k := start_shape ha g (by simpa [w,x₁] using hi)
  obtain ⟨v,hv,ev⟩ := finish ha sz H k
  refine ⟨v,mem_filter.mpr ⟨mem_univ _,hv,?_⟩⟩
  rw [begins,ev _ (show (x₀ H).val < 4 by simp [x₀]),
    ev _ (show (x₁ H).val < 4 by simp [x₁]),
    ev _ (show (x₂ H).val < 4 by simp [x₂]),
    ev _ (show (x₃ H).val < 4 by simp [x₃])]
  exact g

theorem square_pos (ha : Antitone lam) (sz : ∑ i, lam i = n) :
    0 < square n lam ↔ Nonhook lam := by
  constructor
  · intro e
    rw [square] at e
    split at e
    · obtain ⟨w,hw⟩ := card_pos.mp e
      obtain ⟨h,g⟩ := (mem_filter.mp hw).2
      exact contains_square h g
    · omega
  intro h
  have H := four_le ha sz h
  rw [square,dite_eq_left H]
  exact card_pos.mpr (extend_square ha sz H h)

end Tableau

end ModularDefect

end
end CommutingLifts
