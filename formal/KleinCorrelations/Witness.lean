import KleinCorrelations.Complex
import KleinCorrelations.Proportional

/-! # A clausewise witness and a uniform estimate for arbitrary weights -/

noncomputable section

open Real

namespace KleinCorrelations

variable {X J Q E : Type*} [Fintype X]

lemma admissible.large {m : X → ℕ} {d : X → ℝ} (hd : d ∈ admissible m) :
    ∃ x, 0 < m x ∧ π / total m ≤ d x := by
  have hm : ∃ x, 0 < m x := by
    by_contra! h
    have hz (x : X) := Nat.eq_zero_of_le_zero (h x)
    have hb := hd.2
    simp [budget, hz] at hb
    exact pi_ne_zero hb.symm
  have ht : (total m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (total_pos hm).ne'
  by_contra! h
  have hlt : budget m d < budget m (fun _ => π / total m) := by
    apply Finset.sum_lt_sum
    · intro x _
      rcases (m x).eq_zero_or_pos with hx | hx
      · simp [hx]
      exact mul_le_mul_of_nonneg_left (h x hx).le (Nat.cast_nonneg _)
    · obtain ⟨x, hx⟩ := hm
      exact ⟨x, Finset.mem_univ _, mul_lt_mul_of_pos_left (h x hx) (by exact_mod_cast hx)⟩
  rw [hd.2, budget, ← Finset.sum_mul, ← Nat.cast_sum, ← total, mul_div_cancel₀ _ ht] at hlt
  exact lt_irrefl π hlt

theorem atom_bound (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (m : X → ℕ) (d : X → ℝ) (hd : d ∈ admissible m)
    (β : ℝ) (hβ : ∀ x, 0 < m x → β ≤ μ x) :
    β * penalty (π / total m) ≤ cost μ d := by
  obtain ⟨x, hx, hd'⟩ := admissible.large hd
  refine (mul_le_mul_of_nonneg_right (hβ x hx) (sq_nonneg _)).trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left
    (penalty_mono (div_nonneg pi_pos.le (Nat.cast_nonneg _)) (hd.1 x).2 hd') (hμ x))
  exact Finset.single_le_sum (f := fun y => μ y * penalty (d y))
    (fun y _ => mul_nonneg (hμ y) (sq_nonneg _)) (Finset.mem_univ _)

variable [DecidableEq X] [Fintype J] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma total_count (w : List X) : total (fun x => w.count x) = w.length := by
  have h := sum_count w (fun _ => (1 : ℤ))
  simpa [total, ← Nat.cast_sum] using h

/-- This word can have repeated clauses and need not be an exact lift. -/
theorem word_bound (L : J → X → Q) (b : X → ℤ) (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (S : ComplexStrategy J Q E) (w : List X) (he : ∀ j, Erases (w.map (L j)))
    (ho : Odd (w.map b).sum) (β : ℝ) (hβ : ∀ x ∈ w, β ≤ μ x) :
    β * sin (π / (2 * (w.length : ℝ))) ^ 2 ≤ complexLoss L b μ S := by
  letI := InnerProductSpace.rclikeToReal ℂ E
  rw [loss_real]
  obtain ⟨d, hd, hle⟩ := game_lower L b μ hμ S.realify w he ho
  have h := (atom_bound μ hμ _ _ hd β (fun x hx => hβ x (List.count_pos_iff.mp hx))).trans hle
  rwa [total_count, penalty, div_div, mul_comm _ (2 : ℝ)] at h

end KleinCorrelations
