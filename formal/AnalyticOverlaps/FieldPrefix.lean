import AnalyticOverlaps.FieldBinary

/-!
# The common outer contraction

A single prefix gives a common invariant disk and an upper bound
of one half on the derivatives of both blocks.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω : Set ℂ} {r R a d κ : ℝ} {i j : ι}

lemma prefix_formula (hφ : ∀ i, Branch Ω (φ i))
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z) (k : ℕ) (b : Bool) {z : ℂ} (hz : z ∈ Ω) :
    word φ (twoWords i j k b) z = (a : ℂ) ^ k * φ (letter i j b) z := by
  rw [twoWords, word, Function.comp_apply]
  exact word_linear (hφ i) hlin _ ((hφ _).maps hz)

lemma prefix_derivative (ho : IsOpen Ω) (hφ : ∀ i, Branch Ω (φ i))
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z) (k : ℕ) (b : Bool) {z : ℂ} (hz : z ∈ Ω) :
    ‖deriv (word φ (twoWords i j k b)) z‖ =
      |a| ^ k * ‖deriv (φ (letter i j b)) z‖ := by
  have he : word φ (twoWords i j k b) =ᶠ[𝓝 z] fun y => (a : ℂ) ^ k * φ (letter i j b) y := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact prefix_formula hφ hlin k b hy
  have hd := ((hφ (letter i j b)).analytic z hz).differentiableAt.hasDerivAt
  rw [he.deriv_eq, (hd.const_mul ((a : ℂ) ^ k)).deriv, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs]

lemma prefix_gap (hφ : ∀ i, Branch Ω (φ i))
    (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (k : ℕ) (b c : Bool) {x y : ℂ} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    dist (word φ (twoWords i j k b) x) (word φ (twoWords i j k c) y) =
      |a| ^ k * dist (φ (letter i j b) x) (φ (letter i j c) y) := by
  rw [prefix_formula hφ hlin k b hx, prefix_formula hφ hlin k c hy,
    dist_eq_norm, ← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    dist_eq_norm]

theorem choose_prefix (ho : IsOpen Ω) (hΩ : Ω ⊆ closedBall 0 R)
    (hφ : ∀ i, Branch Ω (φ i)) (hlin : ∀ z ∈ Ω, φ i z = (a : ℂ) * z)
    (ha' : |a| < 1) (hr : 0 < r) (hs : closedBall (0 : ℂ) (2 * r) ⊆ Ω) (j : ι) :
    ∃ k : ℕ, ∀ b, ∀ z ∈ closedBall (0 : ℂ) (2 * r),
      ‖word φ (twoWords i j k b) z‖ ≤ r ∧ ‖deriv (word φ (twoWords i j k b)) z‖ ≤ 1 / 2 := by
  obtain ⟨M, _, hb⟩ := binary_bound (isCompact_closedBall (0 : ℂ) (2 * r))
    (fun b => deriv (φ (letter i j b)))
    (fun b => (hφ _).analytic.deriv.continuousOn.mono hs)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg a) ha'
  have hR := (ht.mul_const R).eventually (gt_mem_nhds (show 0 * R < r by simpa))
  have hM := (ht.mul_const M).eventually
    (gt_mem_nhds (show 0 * M < 1 / 2 by rw [zero_mul]; norm_num))
  obtain ⟨k, hk, hk'⟩ := (hR.and hM).exists
  refine ⟨k, ?_⟩
  intro b z hz
  rw [prefix_formula hφ hlin k b (hs hz), norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, prefix_derivative ho hφ hlin k b (hs hz)]
  exact ⟨(mul_le_mul_of_nonneg_left
    (mem_closedBall_zero_iff.mp (hΩ ((hφ _).maps (hs hz)))) (by positivity)).trans hk.le,
    (mul_le_mul_of_nonneg_left (hb b z hz) (by positivity)).trans hk'.le⟩

end AnalyticOverlaps.Field
