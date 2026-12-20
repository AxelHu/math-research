import DerivativeDecay.Density

/-!
# The order of the parameter choices

Use a simplex of radius at most u/B and allow reconstruction cost G B/u,
with a second derivative bound R B². The tolerances for alignment and
normalized transport may both be chosen as u². This choice is independent
of the block length. The Jensen loss depends on that length.
-/

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]


namespace Block
open Filter Topology

/-- After normalization by frequency there is a strictly positive tiny
scale, however large the fixed basis and curvature costs. -/
theorem choose_radius (d G R : ℝ) :
    ∃ u ∈ Set.Ioo (0 : ℝ) 1,
      d * (G * (4 * u + 20 * u * (1 + u ^ 2) + R * u)) ^ 2 < 1 / 4 := by
  let f (u : ℝ) := d * (G * (4 * u + 20 * u * (1 + u ^ 2) + R * u)) ^ 2
  have h : ContinuousAt f 0 := by
    unfold f
    fun_prop
  have h' : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := tendsto_nhdsWithin_of_tendsto_nhds h
  have hm : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  exact (hm.and (h'.eventually (gt_mem_nhds (by norm_num [f] : f 0 < 1 / 4)))).exists

theorem radius_budget {d G R B u : ℝ} (hu : 0 < u) (hB : 0 < B)
    (hb : d * (G * (4 * u + 20 * u * (1 + u ^ 2) + R * u)) ^ 2 < 1 / 4) :
    d * (G * B / u * (4 * u ^ 2 + 4 * (5 * u ^ 2) * (1 + u ^ 2) + R * u ^ 2)) ^ 2 <
      B ^ 2 / 4 := by
  have h := mul_lt_mul_of_pos_right hb (sq_pos_of_pos hB)
  convert h using 1
  · field_simp
    ring
  · ring

theorem step_budget {R B u : ℝ} (hR : 0 ≤ R) (hB : 0 < B) {z : ℝ}
    (hz : 0 ≤ z) (h : z ≤ u / B) : R * B ^ 2 * z ^ 2 ≤ R * u ^ 2 := by
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hB.le hz)
    (by rw [mul_comm]; exact (le_div_iff₀ hB).mp h) _) hR

/-- Only now is the probability floor raised to the block length. -/
def jensenLoss (p u : ℝ) (n : ℕ) : ℝ := p ^ n * (u ^ 2) ^ 2 / 2

theorem jensenLoss_range {p u : ℝ} (hp : p ∈ Set.Ioc (0 : ℝ) 1)
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    jensenLoss p u n ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
  have h := hp.1
  have h' := hu.1
  unfold jensenLoss
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ (by norm_num)⟩
  exact mul_le_one₀ (pow_le_one₀ h.le hp.2) (sq_nonneg _)
    (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ h'.le hu.2.le))

theorem word_loss (T : Block X J E) {p : ℝ} (hp : 0 < p) (hf : ∀ x j, p ≤ T.p x j)
    (u : ℝ) (n : ℕ) (x : X) (w : Fin n → J) :
    2 * jensenLoss p u n ≤ (T.words n).p x w * (u ^ 2) ^ 2 := by
  unfold jensenLoss
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact mul_le_mul_of_nonneg_right (T.words_floor hp hf n x w) (sq_nonneg _)


end Block

end
end DerivativeDecay
