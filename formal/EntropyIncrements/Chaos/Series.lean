import EntropyIncrements.Chaos.Kernel

/-!
# A series for the correlation of exponential sums

A representation records the linear combination of `tilt t * t^n` induced
by a finite linear combination of the corresponding exponential vectors.
No uniqueness of the chosen presentation is needed.
-/

noncomputable section

open Real
open scoped RealInnerProductSpace

namespace EntropyIncrements.Gauss.Chaos

/-- The finite linear combinations of the generating pairs. -/
inductive Rep : H → (ℕ → ℝ) → Prop where
  | gen (t : ℝ) : Rep (vec t) (fun n => tilt t * t ^ n)
  | zero : Rep 0 0
  | add {f g : H} {u v : ℕ → ℝ} : Rep f u → Rep g v → Rep (f + g) (u + v)
  | smul (c : ℝ) {f : H} {u : ℕ → ℝ} : Rep f u → Rep (c • f) (c • u)

lemma exists_rep {f : H} (hf : f ∈ Submodule.span ℝ (Set.range vec)) :
    ∃ u, Rep f u := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact ⟨_, .gen t⟩
  | zero => exact ⟨_, .zero⟩
  | add f g _ _ ihf ihg =>
      obtain ⟨u, hu⟩ := ihf
      obtain ⟨v, hv⟩ := ihg
      exact ⟨_, hu.add hv⟩
  | smul c f _ ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨_, hu.smul c⟩

namespace Rep

variable {f g : H} {u v : ℕ → ℝ}

lemma degree_zero (hf : Rep f u) : ⟪vec 0, f⟫ = u 0 := by
  induction hf with
  | gen t => simp [mean_vec]
  | zero => simp
  | add _ _ ihf ihg => simp [inner_add_right, ihf, ihg]
  | smul c _ ih => simp [real_inner_smul_right, ih]

lemma degree_one (hf : Rep f u) : ⟪xVec, f⟫ = u 1 := by
  induction hf with
  | gen t => simp [first_vec]
  | zero => simp
  | add _ _ ihf ihg => simp [inner_add_right, ihf, ihg]
  | smul c _ ih => simp [real_inner_smul_right, ih]

variable (ρ τ : ℝ) (h : ρ ^ 2 + τ ^ 2 = 1)

private lemma hasSum_gen (s : ℝ) (hg : Rep g v) :
    HasSum (fun n : ℕ => ρ ^ n * (tilt s * s ^ n * v n) / (n.factorial : ℝ))
      (corr ρ τ h (vec s) g) := by
  induction hg with
  | gen t =>
      rw [corr_vec]
      have hexp : HasSum (fun n : ℕ => (ρ * (s * t)) ^ n / (n.factorial : ℝ))
          (exp (ρ * (s * t))) := by
        rw [Real.exp_eq_exp_ℝ]
        exact NormedSpace.expSeries_div_hasSum_exp _
      apply (hexp.mul_left (tilt s * tilt t)).congr_fun
      intro n
      simp only [mul_pow]
      ring
  | zero =>
      simp only [corr, map_zero, inner_zero_right, Pi.zero_apply, mul_zero, zero_div]
      exact hasSum_zero
  | add _ _ ihg ihg' =>
      rw [corr, map_add, inner_add_right]
      apply (ihg.add ihg').congr_fun
      intro n
      simp only [Pi.add_apply]
      ring
  | smul c _ ih =>
      rw [corr, map_smul, real_inner_smul_right]
      apply (ih.mul_left c).congr_fun
      intro n
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

/-- Each degree contributes the correlation parameter to that power. -/
lemma hasSum_corr (hf : Rep f u) (hg : Rep g v) :
    HasSum (fun n : ℕ => ρ ^ n * (u n * v n) / (n.factorial : ℝ))
      (corr ρ τ h f g) := by
  induction hf with
  | gen t => exact hasSum_gen ρ τ h t hg
  | zero =>
      simp only [corr, map_zero, inner_zero_left, Pi.zero_apply, zero_mul, mul_zero, zero_div]
      exact hasSum_zero
  | add _ _ ihf ihf' =>
      rw [corr, map_add, inner_add_left]
      apply (ihf.add ihf').congr_fun
      intro n
      simp only [Pi.add_apply]
      ring
  | smul c _ ih =>
      rw [corr, map_smul, real_inner_smul_left]
      apply (ih.mul_left c).congr_fun
      intro n
      simp only [Pi.smul_apply, smul_eq_mul]
      ring

lemma hasSum_sq (hf : Rep f u) :
    HasSum (fun n : ℕ => (u n) ^ 2 / (n.factorial : ℝ)) ⟪f, f⟫ := by
  simpa only [corr_one, one_pow, one_mul, sq] using hf.hasSum_corr 1 0 (by norm_num) hf

private lemma degree_two_le (ρ : ℝ) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1)
    (n : ℕ) (hn : 2 ≤ n) (u v : ℝ) :
    2 * (ρ ^ n * (u * v) / (n.factorial : ℝ)) ≤
      ρ ^ 2 * (u ^ 2 / (n.factorial : ℝ) + v ^ 2 / (n.factorial : ℝ)) := by
  have huv : 2 * (u * v) ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg (u - v)]
  have hmain := (mul_le_mul_of_nonneg_left huv (pow_nonneg hρ n)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hρ hr hn)
      (add_nonneg (sq_nonneg u) (sq_nonneg v)))
  calc
    _ = ρ ^ n * (2 * (u * v)) / (n.factorial : ℝ) := by ring
    _ ≤ ρ ^ 2 * (u ^ 2 + v ^ 2) / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right hmain (by positivity)
    _ = _ := by ring

/-- Remove the two low degrees before estimating, so no exact orthogonality
is required of the approximations. -/
lemma remainder_le (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) (hf : Rep f u) (hg : Rep g v) :
    2 * (corr ρ τ h f g - ⟪vec 0, f⟫ * ⟪vec 0, g⟫ - ρ * (⟪xVec, f⟫ * ⟪xVec, g⟫)) ≤
      ρ ^ 2 * (⟪f, f⟫ + ⟪g, g⟫) := by
  rw [hf.degree_zero, hg.degree_zero, hf.degree_one, hg.degree_one]
  have hl := (((hf.hasSum_corr ρ τ h hg).sub
    (hasSum_ite_eq (0 : ℕ) (u 0 * v 0))).sub
    (hasSum_ite_eq (1 : ℕ) (ρ * (u 1 * v 1)))).mul_left 2
  have hu := (hf.hasSum_sq.add hg.hasSum_sq).mul_left (ρ ^ 2)
  apply hasSum_le _ hl hu
  intro n
  by_cases h0 : n = 0
  · subst n
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one,
      if_true, sub_self, zero_ne_one, if_false, mul_zero]
    positivity
  by_cases h1 : n = 1
  · subst n
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, one_ne_zero,
      if_false, sub_zero, if_true, sub_self, mul_zero]
    positivity
  simp only [if_neg h0, if_neg h1, sub_zero]
  exact degree_two_le ρ hρ hr n (by omega) _ _

end Rep

end EntropyIncrements.Gauss.Chaos
