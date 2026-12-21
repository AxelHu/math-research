import CompactOrbit.Atoms

/-!
# Nonzero quotients have a uniform positive exact rate

Write χ in nats per letter. The normalized rate has the same units as dimension.
-/

noncomputable section
open Filter Topology
open scoped Classical

namespace CompactOrbit

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {b : Blocks I E}

theorem Blocks.pool_pos (b : Blocks I E) (Q : Submodule ℝ E) (n : ℕ) (u : LetterWord I n) :
    0 < pool (b.prob n) (b.word n) Q u := by
  apply Finset.sum_pos'
  · intro v _
    split_ifs
    · exact (b.prob_pos _ _).le
    · exact le_rfl
  · exact ⟨u, Finset.mem_univ _, by simpa using b.prob_pos n u⟩

theorem Blocks.Missing.entropy_bound {m : ℕ} {δ : ℝ}
    (hm : b.Missing m) (hd : ∀ u, δ ≤ b.prob m u) (hd' : δ < 1)
    (Q : Submodule ℝ E) (hq : Q ≠ ⊥) (k : ℕ) :
    k * -Real.log (1 - δ) ≤ entropy (b.prob (k*m)) (b.word (k*m)) Q := by
  calc
    _ = ∑ u, b.prob (k*m) u * (k * -Real.log (1-δ)) := by
      rw [← Finset.sum_mul, b.prob_sum, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro u _
      apply mul_le_mul_of_nonneg_left _ (b.prob_pos _ _).le
      have h := Real.log_le_log (b.pool_pos Q _ u) (hm.pool_decay hd hd' Q hq k u)
      rw [Real.log_pow] at h
      linarith

variable {G : Subgroup (E ≃ₗ[ℝ] E)} {R : Submodule ℝ E → ℝ} {χ : ℝ}

theorem Rates.quantitative (h : Rates G b.prob b.word χ R) (hχ : 0 < χ)
    {m : ℕ} {δ : ℝ} (hm : 0 < m) (he : b.Missing m)
    (hd : ∀ u, δ ≤ b.prob m u) (hd' : δ < 1)
    {Q : Submodule ℝ E} (hs : Stable G Q) (hq : Q ≠ ⊥) :
    -Real.log (1 - δ) / (m * χ) ≤ R Q := by
  have hseq : Tendsto (fun k : ℕ => k * m) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hm) tendsto_id
  apply ge_of_tendsto ((h Q hs).comp hseq)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  simp only [Function.comp_apply, Nat.cast_mul]
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  apply (le_div_iff₀ (by positivity : 0 < (k : ℝ) * m * χ)).mpr
  calc
    _ = k * -Real.log (1 - δ) := by field_simp
    _ ≤ _ := he.entropy_bound hd hd' Q hq k

/-- One lower bound works for all stable nonzero quotients at the same time. -/
theorem Rates.uniform_positive (h : Rates G b.prob b.word χ R) (hχ : 0 < χ)
    (hg : b.Geometry) :
    ∃ c : ℝ, 0 < c ∧ ∀ Q, Stable G Q → Q ≠ ⊥ → c ≤ R Q := by
  obtain ⟨m, hm, he⟩ := hg.missing
  obtain ⟨δ, hd, hd', hf⟩ := b.prob_floor m
  have hlog := Real.log_neg (sub_pos.mpr hd') (by linarith : 1 - δ < 1)
  exact ⟨_, div_pos (neg_pos.mpr hlog) (mul_pos (Nat.cast_pos.mpr hm) hχ),
    fun _ hs hq => h.quantitative hχ hm he hf hd' hs hq⟩

end CompactOrbit
