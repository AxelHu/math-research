import KleinCorrelations.Minimum

/-!
# Equal-angle extremizer

Average a pair of entries of a finite list with sum π. The error cost
cannot increase, even when an angle is greater than π/2. Minimizing
the squared norm among minimizers avoids a limiting argument.
-/

noncomputable section

open Real

namespace KleinCorrelations

lemma pair_penalty {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b ≤ π) :
    2 * penalty ((a+b)/2) ≤ penalty a + penalty b := by
  have hm : 0 ≤ cos ((a+b)/2) := cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], by linarith⟩
  have hp : cos a + cos b ≤ 2 * cos ((a+b)/2) := by
    rw [cos_add_cos]
    exact mul_le_of_le_one_right (by positivity) (cos_le_one _)
  simp only [penalty_eq]
  linarith

variable {X : Type*} [Fintype X]

private lemma change_two [DecidableEq X] (u : X → ℝ) (f : ℝ → ℝ)
    (i j : X) (hij : i ≠ j) (t : ℝ) :
    (∑ x, f (if x = i ∨ x = j then t else u x)) =
      (∑ x, f (u x)) + (f t - f (u i)) + (f t - f (u j)) := by
  have h (x : X) : f (if x = i ∨ x = j then t else u x) =
      f (u x) + (if x = i then f t - f (u i) else 0) +
        (if x = j then f t - f (u j) else 0) := by
    by_cases hi : x = i
    · subst x; simp [hij]
    by_cases hj : x = j
    · subst x; simp [hi]
    simp [hi, hj]
  simp only [h, Finset.sum_add_distrib]
  simp

private def energy (u : X → ℝ) := ∑ x, u x ^ 2

private lemma flat (u : X → ℝ) (hu : ∀ x, u x ∈ Set.Icc (0 : ℝ) π)
    (hs : ∑ x, u x = π)
    (hm : ∀ v : X → ℝ, (∀ x, v x ∈ Set.Icc (0 : ℝ) π) → ∑ x, v x = π →
      (∑ x, penalty (v x)) ≤ ∑ x, penalty (u x) → energy u ≤ energy v) :
    ∀ i j, u i = u j := by
  classical
  intro i j
  by_cases hij : i = j
  · exact congrArg u hij
  have hsum : u i + u j ≤ π := by
    rw [← hs, ← Finset.sum_pair (f := u) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => (hu k).1)
  let t := (u i + u j) / 2
  let v := fun x => if x = i ∨ x = j then t else u x
  have ht : t ∈ Set.Icc (0 : ℝ) π :=
    ⟨div_nonneg (add_nonneg (hu i).1 (hu j).1) (by norm_num), by unfold t; linarith [pi_pos]⟩
  have hv (x : X) : v x ∈ Set.Icc (0 : ℝ) π := by
    unfold v
    split
    · exact ht
    · exact hu x
  have hvs : ∑ x, v x = π := by
    have he := change_two u id i j hij t
    simp only [id_eq] at he
    unfold v
    rw [he, hs]
    unfold t
    ring
  have hvp : (∑ x, penalty (v x)) ≤ ∑ x, penalty (u x) := by
    unfold v
    rw [change_two u penalty i j hij t]
    unfold t
    linarith [pair_penalty (hu i).1 (hu j).1 hsum]
  have he := hm v hv hvs hvp
  unfold energy v at he
  rw [change_two u (fun a => a ^ 2) i j hij t] at he
  have hz : (u i - u j) ^ 2 = 0 := by
    unfold t at he
    nlinarith [sq_nonneg (u i - u j)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- Exact bound with one coordinate per occurrence of a clause. -/
theorem equal_angle [Nonempty X] (d : X → ℝ) (hd : ∀ x, d x ∈ Set.Icc (0 : ℝ) π)
    (hs : (∑ x, d x) = π) :
    Fintype.card X * penalty (π / Fintype.card X) ≤ ∑ x, penalty (d x) := by
  let μ := fun _ : X => (1 : ℝ)
  let m := fun _ : X => (1 : ℕ)
  let i : X := Classical.choice ‹Nonempty X›
  obtain ⟨w, hw, hwmin⟩ := exists_minimum μ (m := m) ⟨i, by simp [m]⟩
  have hc : Continuous (cost μ) := by
    unfold cost penalty
    exact continuous_finset_sum _ (fun x _ =>
      continuous_const.mul (((Real.continuous_sin.comp ((continuous_apply x).div_const 2))).pow 2))
  have he : Continuous (energy (X := X)) :=
    continuous_finset_sum _ (fun x _ => (continuous_apply x).pow 2)
  let S := admissible m ∩ {y | cost μ y ≤ cost μ w}
  have hS : IsCompact S :=
    (compact_admissible m).inter_right (isClosed_le hc continuous_const)
  obtain ⟨u, hu, hmin⟩ := hS.exists_isMinOn ⟨w, hw, (le_refl (cost μ w))⟩ he.continuousOn
  have hsum : ∑ x, u x = π := by simpa [budget, m] using hu.1.2
  have hm : cost μ u ≤ cost μ w := hu.2
  have hf : ∀ j k, u j = u k := by
    apply flat u hu.1.1 hsum
    intro v hv hvs hvp
    have hle : cost μ v ≤ cost μ u := by simpa [cost, μ] using hvp
    exact hmin (show v ∈ S from ⟨⟨hv, by simpa [budget, m] using hvs⟩, hle.trans hm⟩)
  have hu' (x : X) : u x = π / Fintype.card X := by
    apply (eq_div_iff (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := X)) : (Fintype.card X : ℝ) ≠ 0)).mpr
    calc
      _ = ∑ _ : X, u x := by simp [mul_comm]
      _ = ∑ y, u y := Finset.sum_congr rfl fun y _ => hf x y
      _ = π := hsum
  have hdm : d ∈ admissible m := ⟨hd, by simpa [budget, m] using hs⟩
  simpa [cost, μ, hu'] using hm.trans (hwmin hdm)

end KleinCorrelations
