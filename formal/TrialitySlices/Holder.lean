import TrialitySlices.UniformLimit
import TrialitySlices.Density

/-!
# Hölder densities from the layer criterion

A Lipschitz cost of `2^(n*λ)` for the n-th smoothed density converts the
uniform convergence rate `2^(-n*α)` into exponent `α/(λ+α)`. The raw
scalar kernels give λ = 2. A bound on the derivative increments can
reduce this loss.
-/

namespace TrialitySlices

open MeasureTheory Filter Topology
open scoped ENNReal

private theorem pick_frequency {r α l : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hα : 0 < α) (hl : 0 ≤ l) :
    ∃ n : ℕ, ((2 : ℝ) ^ (-α)) ^ n ≤ 2 ^ α * r ^ (α / (l + α)) ∧
      ((2 : ℝ) ^ n) ^ l * r ≤ r ^ (α / (l + α)) := by
  let s := -1 / (l + α)
  have hs : s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  have hh := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 hs
  obtain ⟨n, hlow, hhi⟩ := exists_nat_pow_near hh (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_, ?_⟩
  · have hm := Real.rpow_le_rpow_of_nonpos (show 0 < r ^ s by positivity)
      hhi.le (neg_nonpos.mpr hα.le)
    rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num),
      ← Real.rpow_mul hr.le, show s * -α = α / (l + α) by unfold s; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) α, ← div_eq_mul_inv] at hm
    rw [← Real.rpow_mul_natCast (by norm_num), mul_comm (-α),
      Real.rpow_natCast_mul (by norm_num), mul_comm (_ ^ α)]
    exact (div_le_iff₀ (by positivity)).mp hm
  · apply (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hlow hl) hr.le).trans
    rw [← Real.rpow_mul hr.le, ← Real.rpow_add_one hr.ne']
    have hs' : s * l + 1 = α / (l + α) := by
      unfold s
      field_simp
      ring
    exact le_of_eq (by rw [hs'])

theorem holder_of_rate {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {K A α l : ℝ}
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hα : 0 < α) (hl : 0 ≤ l)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ K)
    (happrox : ∀ n x, |f n x - g x| ≤ K * ((2 : ℝ) ^ (-α)) ^ n)
    (hlip : ∀ n x y, |f n x - f n y| ≤ A * ((2 : ℝ) ^ n) ^ l * |x - y|) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y, |g x - g y| ≤ B * |x - y| ^ (α / (l + α)) := by
  let B := K + (2 * K * 2 ^ α + A)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B, hb, ?_⟩
  intro x y
  by_cases he : x = y
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg hb (by positivity)
  have hxy := abs_pos.mpr (sub_ne_zero.mpr he)
  by_cases h : |x - y| ≤ 1
  · obtain ⟨n, hn₁, hn₂⟩ := pick_frequency hxy h hα hl
    have h₁ := (happrox n x).trans (mul_le_mul_of_nonneg_left hn₁ hK)
    have h₂ := (happrox n y).trans (mul_le_mul_of_nonneg_left hn₁ hK)
    have h₃ := hlip n x y
    rw [mul_assoc] at h₃
    have h₄ := h₃.trans (mul_le_mul_of_nonneg_left hn₂ hA)
    have h₅ := abs_sub_le (g x) (f n x) (g y)
    have h₆ := abs_sub_le (f n x) (f n y) (g y)
    rw [abs_sub_comm (g x) (f n x)] at h₅
    unfold B
    linarith [mul_nonneg hK (show 0 ≤ |x - y| ^ (α / (l + α)) by positivity)]
  · have hp := Real.one_le_rpow (le_of_not_ge h) (show 0 ≤ α / (l + α) by positivity)
    have hle : K ≤ B := le_add_of_nonneg_right (by positivity)
    apply le_trans _ (hle.trans (le_mul_of_one_le_right hb hp))
    exact abs_le.mpr ⟨by linarith [(hg y).2, (hg x).1], by linarith [(hg x).2, (hg y).1]⟩

variable {V R : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedRing R] [NormedAlgebra ℝ R]
  (ι F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For finite measures on the real line, the geometric inputs for the
increments give an actual density, with no assumption about atoms. -/
theorem density_of_layers (T : CliffordTrace V R) (P : Roots) {D C α : ℝ}
    (hC : 0 < C) (hD : D ≤ 6) (hα : 0 < α) (hstrict : α < (2 * D - 11) / 4)
    (roth : ∀ t : ℝ, 1 < t → RothFinite P.θ t) :
    ∃ (p τ c : ℝ) (m : ℕ), 3 < p ∧ 0 < τ ∧ 0 < c ∧
      ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (f : ℕ → ℝ → ℝ) (L M A l : ℝ),
      Approximation ν f → 0 ≤ L → 0 ≤ M → 0 ≤ A → 0 ≤ l → (∀ i, f 0 i ≤ M) →
      (∀ n x y, |f n x - f n y| ≤ A * ((2 : ℝ) ^ n) ^ l * |x - y|) →
      (∀ (n : ℕ) (B : ℝ), 0 ≤ B → (∀ j ≤ n, ∀ i, f j i ≤ B) →
        ∀ i, Increment ι F T P D C L p τ c m n (1 + B) (f (n + 1) i - f n i)) →
      ∃ (g : ℝ → ℝ) (K B : ℝ), Continuous g ∧ (∀ y, 0 ≤ g y ∧ g y ≤ K) ∧
        ν = volume.withDensity (fun y ↦ ENNReal.ofReal (g y)) ∧
        (∀ x y, |g x - g y| ≤ B * |x - y| ^ (α / (l + α))) := by
  obtain ⟨p, τ, c, m, hp, hτ, hc, hunif⟩ :=
    uniform_limit ι F T P hC hD hα hstrict roth
  refine ⟨p, τ, c, m, hp, hτ, hc, ?_⟩
  intro ν hν f L M A l W hL hM hA hl hstart hlip hinc
  obtain ⟨K, g, hK, h⟩ := hunif ℝ f L M hL hM hstart hinc
  have hsmall := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (2 : ℝ) ^ (-α))
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα))
  have hconv : TendstoUniformly f g atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have ht := hsmall.const_mul K
    rw [mul_zero] at ht
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    intro x
    rw [Real.dist_eq, abs_sub_comm]
    exact ((h n x).2).trans_lt hn
  have hg : ∀ y, 0 ≤ g y ∧ g y ≤ K := fun y ↦
    ⟨ge_of_tendsto' (hconv.tendsto_at y) (fun n ↦ W.nonneg n y),
      le_of_tendsto' (hconv.tendsto_at y) (fun n ↦ (h n y).1)⟩
  obtain ⟨B, _, hB⟩ := holder_of_rate hK hA hα hl hg (fun n y ↦ (h n y).2) hlip
  exact ⟨g, K, B, hconv.continuous (Eventually.of_forall W.continuous).frequently,
    hg, W.density (fun n y ↦ (h n y).1) hconv.tendsto_at, hB⟩

end TrialitySlices
