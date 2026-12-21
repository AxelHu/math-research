import BarrierPhase.Family

/-!
# The exact finite-horizon recursion

Positions are relative to the current barrier, with zero legal.
Survival is the infimum of the decreasing horizon probabilities.
-/

namespace BarrierPhase.Family

open Real Filter Topology

noncomputable section

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] (F : Family Ω ι)

def val (δ : ℝ) : ℕ → ℝ → ℝ
  | 0, y => if y ≤ 0 then 1 else 0
  | n+1, y => if y ≤ 0 then F.next (fun t ↦ val δ n (y+t-δ)) else 0

def survival (δ y : ℝ) := sInf (Set.range fun n ↦ F.val δ n y)

theorem val_legal {y : ℝ} (hy : y ≤ 0) (δ : ℝ) (n : ℕ) :
    F.val δ (n+1) y = F.next (fun t ↦ F.val δ n (y+t-δ)) := by rw [val,if_pos hy]

theorem val_illegal {y : ℝ} (hy : ¬ y ≤ 0) (δ : ℝ) (n : ℕ) :
    F.val δ n y = 0 := by cases n <;> rw [val,if_neg hy]

theorem val_bounds (δ : ℝ) (n : ℕ) (y : ℝ) :
    0 ≤ F.val δ n y ∧ F.val δ n y ≤ 1 := by
  induction n generalizing y with
  | zero => rw [val]; split <;> norm_num
  | succ n ih =>
    by_cases hy : y ≤ 0
    · rw [F.val_legal hy]
      exact F.next_bounds fun _ ↦ ih _
    · rw [F.val_illegal hy]
      norm_num

theorem val_decreasing (δ : ℝ) (n : ℕ) (y : ℝ) :
    F.val δ (n+1) y ≤ F.val δ n y := by
  induction n generalizing y with
  | zero =>
    by_cases hy : y ≤ 0
    · rw [show F.val δ 0 y = 1 by rw [val,if_pos hy]]
      exact (F.val_bounds _ _ _).2
    · rw [F.val_illegal hy,F.val_illegal hy]
  | succ n ih =>
    by_cases hy : y ≤ 0
    · rw [F.val_legal hy,F.val_legal hy]
      exact F.next_mono (fun _ ↦ F.val_bounds _ _ _) (fun _ ↦ ih _)
    · rw [F.val_illegal hy,F.val_illegal hy]

theorem survival_le (δ y : ℝ) (n : ℕ) : F.survival δ y ≤ F.val δ n y :=
  csInf_le (show BddBelow (Set.range fun m ↦ F.val δ m y) from
    ⟨0, by rintro _ ⟨m,rfl⟩; exact (F.val_bounds _ m _).1⟩)
    (Set.mem_range_self n)

theorem le_survival {δ y a : ℝ} (h : ∀ n, a ≤ F.val δ (n+1) y) :
    a ≤ F.survival δ y := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  exact (h n).trans (F.val_decreasing δ n y)

theorem val_tendsto (δ y : ℝ) : Tendsto (fun n ↦ F.val δ n y)
    atTop (𝓝 (F.survival δ y)) := by
  apply tendsto_atTop_ciInf
  · exact antitone_nat_of_succ_le fun n ↦ F.val_decreasing δ n y
  · exact ⟨0, by rintro _ ⟨m,rfl⟩; exact (F.val_bounds _ m _).1⟩

theorem subsolution {δ : ℝ} {f : ℝ → ℝ}
    (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hk : ∀ y, ¬ y ≤ 0 → f y = 0)
    (he : ∀ y, y ≤ 0 → 0 < f y →
      f y ≤ F.next (fun t ↦ f (y+t-δ)))
    (n : ℕ) (y : ℝ) : f y ≤ F.val δ n y := by
  induction n generalizing y with
  | zero =>
    by_cases hy : y ≤ 0
    · rw [val,if_pos hy]
      exact (hb y).2
    · rw [hk y hy,F.val_illegal hy]
  | succ n ih =>
    by_cases hy : y ≤ 0
    · rcases (hb y).1.eq_or_lt with h|h
      · rw [← h]
        exact (F.val_bounds _ _ _).1
      · rw [F.val_legal hy]
        exact (he y hy h).trans
          (F.next_mono (fun _ ↦ F.val_bounds _ _ _) (fun _ ↦ ih _))
    · rw [hk y hy,F.val_illegal hy]

end

end BarrierPhase.Family
