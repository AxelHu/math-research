module
public import CommutingLifts.CommonGraphsPositive
public import CommutingLifts.CommonGraphsDiagrams

/-!
# Common expansions for actual unicellular LLT products through second row two
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

variable {n : ℕ}

theorem interval_complete : Interval (complete n) := fun _ _ _ _ _ _ => ⟨rfl,rfl⟩

theorem Cells.interval (D : Cells n) : Interval D.attacks := by
  intro i j k hij hjk e
  have h₁ := (D.sorted i j).mp hij
  have h₂ := (D.sorted j k).mp hjk
  simp only [attacks,decide_eq_true_eq] at e ⊢
  omega

theorem interval_small (A : Attacks (n+1)) (h : Interval A)
    (k : ℕ) (hk : k ≤ 2) (hn : 2*k ≤ n+1) : Counting (profile A k) := by
  match k with
  | 0 => exact Cuts.zero A
  | 1 => exact Cuts.first A
  | 2 => exact Cuts.second A hn h
  | _+3 => omega

theorem Cells.small (D : Cells (n+1)) (k : ℕ) (hk : k ≤ 2)
    (hn : 2*k ≤ n+1) : Counting (D.observed k) := by
  rw [D.observed_eq _ (by omega)]
  exact interval_small _ D.interval k hk hn

end CommonGraphs

end
end CommutingLifts
