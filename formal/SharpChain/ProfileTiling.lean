import SharpChain.ProfileWidth

/-! The sentinel at length one never contributes to an optimal tiling. -/

noncomputable section
namespace SharpChain.Profile

/-- Scores of paths from zero with actual steps of length two or three. -/
inductive Tiling (W : ℕ → ℕ) : ℕ → ℝ → Prop
  | empty : Tiling W 0 0
  | two {i s} : Tiling W i s → Tiling W (i+2) (s + unitValue (W (i+1)))
  | three {i s} : Tiling W i s → Tiling W (i+3) (s + 200/189)

variable {W : ℕ → ℕ} {d : ℕ} {s : ℝ}

theorem Tiling.le (h : Tiling W d s) : s ≤ value W d := by
  induction h with
  | empty => exact (value_zero _).symm.le
  | two _ ih => exact (add_le_add ih le_rfl).trans (val_two W _)
  | three _ ih => exact (add_le_add ih le_rfl).trans (val_three W _)

theorem unit_interval (n : ℕ) : 0 ≤ unitValue n ∧ unitValue n ≤ 1 := by
  rcases n with _|n
  · norm_num [unitValue]
  have hn := unit_mono (by decide : 1 ≤ 1) (show 1 ≤ n+1 by omega)
  exact ⟨le_trans (by norm_num [unitValue]) hn, sub_le_self _ (by positivity)⟩

theorem tiling_value (W : ℕ → ℕ) (d : ℕ) (hd : 2 ≤ d) :
    Tiling W d (value W d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _|_|_|k
    · omega
    · omega
    · simpa only [value, zero_add] using (Tiling.two (Tiling.empty (W := W)))
    change Tiling W (k+3) (value W (k+3))
    rw [value]
    rcases k with _|_|n
    · have hlt : value W (0+1) + unitValue (W (0+2)) ≤ value W 0 + 200/189 := by
        simp only [value]
        linarith only [(unit_interval (W (0+2))).2]
      rw [max_eq_right hlt, value_zero]
      exact Tiling.three Tiling.empty
    · have hlt : value W 1 + 200/189 ≤ value W (1+1) + unitValue (W (1+2)) := by
        rw [show 1+1 = 2 by rfl, value, value]
        linarith only [(unit_interval (W 1)).1, (unit_interval (W (1+2))).1]
      rw [max_eq_left hlt]
      exact Tiling.two (ih 2 (by omega) (by omega))
    rcases le_total (value W (n+2+1) + unitValue (W (n+2+2))) (value W (n+2) + 200/189)
      with h|h
    · rw [max_eq_right h]
      exact Tiling.three (ih _ (by omega) (by omega))
    rw [max_eq_left h]
    exact Tiling.two (ih _ (by omega) (by omega))

/-- The computed optimum is the greatest score of an actual tiling. -/
theorem tiling_maximum (W : ℕ → ℕ) (hd : 2 ≤ d) :
    IsGreatest {s | Tiling W d s} (value W d) :=
  ⟨tiling_value W d hd,fun _ h => Tiling.le h⟩

end SharpChain.Profile
