import EntropyIncrements.Chaos.Series

/-!
# Second-order contraction for pure Gaussian noise

Subtract the constant and linear correlations on the dense subspace
before passing to the limit. After imposing orthogonality on just one
input, scaling that input gives the desired product bound.
-/

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace EntropyIncrements.Gauss

namespace Chaos

/-- The bilinear error estimate on all of Gaussian L². -/
theorem remainder_le (ρ τ : ℝ) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) (h : ρ ^ 2 + τ ^ 2 = 1)
    (f g : H) :
    2 * (corr ρ τ h f g - ⟪vec 0, f⟫ * ⟪vec 0, g⟫ - ρ * (⟪xVec, f⟫ * ⟪xVec, g⟫)) ≤
      ρ ^ 2 * (⟪f, f⟫ + ⟪g, g⟫) := by
  let D := (↑(Submodule.span ℝ (Set.range vec)) : Set H)
  let a : H × H → ℝ := fun p =>
    2 * (corr ρ τ h p.1 p.2 - ⟪vec 0, p.1⟫ * ⟪vec 0, p.2⟫ -
      ρ * (⟪xVec, p.1⟫ * ⟪xVec, p.2⟫))
  let b : H × H → ℝ := fun p => ρ ^ 2 * (⟪p.1, p.1⟫ + ⟪p.2, p.2⟫)
  have ha : Continuous a := by
    unfold a corr
    fun_prop
  have hb : Continuous b := by
    unfold b
    fun_prop
  have hsub : D ×ˢ D ⊆ {p | a p ≤ b p} := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨_, hu⟩ := exists_rep hx
    obtain ⟨_, hv⟩ := exists_rep hy
    exact hu.remainder_le ρ τ h hρ hr hv
  exact closure_minimal hsub (isClosed_le ha hb) ((dense_vec.prod dense_vec) (f, g))

/-- Scaling works also for zero vectors and at both endpoints of the noise interval. -/
theorem corr_sq_le (ρ τ : ℝ) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) (h : ρ ^ 2 + τ ^ 2 = 1)
    (f g : H) (hf0 : ⟪vec 0, f⟫ = 0) (hf1 : ⟪xVec, f⟫ = 0) :
    corr ρ τ h f g ^ 2 ≤ (ρ ^ 2) ^ 2 * ⟪f, f⟫ * ⟪g, g⟫ := by
  have hp : ∀ t : ℝ, 0 ≤ (ρ ^ 2 * ⟪f, f⟫) * (t * t) +
      (-2 * corr ρ τ h f g) * t + ρ ^ 2 * ⟪g, g⟫ := by
    intro t
    have ht := remainder_le ρ τ hρ hr h (t • f) g
    have hlin : corr ρ τ h (t • f) g = t * corr ρ τ h f g := by
      rw [corr, corr, map_smul, real_inner_smul_left]
    rw [hlin, real_inner_smul_right, real_inner_smul_right, hf0, hf1,
      real_inner_smul_left, real_inner_smul_right] at ht
    linarith only [ht]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  linarith only [hd]

end Chaos

open Chaos

/-- For the standard Gaussian, the noise correlation contracts by `ρ²` in
absolute value if the first input is orthogonal to constants and the identity.
No continuity, boundedness or extra moments of either input are required. -/
theorem chaos_contraction (ρ τ : ℝ) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (h : ρ ^ 2 + τ ^ 2 = 1)
    (f g : ℝ → ℝ) (hf : MemLp f 2 std) (hg : MemLp g 2 std)
    (hf0 : (∫ x, f x ∂std) = 0) (hf1 : (∫ x, f x * x ∂std) = 0) :
    (∫ z : ℝ × ℝ, f z.1 * g (ρ * z.1 + τ * z.2) ∂std.prod std) ^ 2 ≤
      (ρ ^ 2) ^ 2 * (∫ x, f x ^ 2 ∂std) * (∫ x, g x ^ 2 ∂std) := by
  have hr : ρ ≤ 1 := by linarith only [h, pow_nonneg hτ 2, sq_nonneg (ρ - 1)]
  have hc := corr_sq_le ρ τ hρ hr h (hf.toLp f) (hg.toLp g)
    ((mean_toLp hf).trans hf0) ((first_toLp hf).trans hf1)
  rw [corr_toLp, inner_toLp hf hf, inner_toLp hg hg] at hc
  simpa only [sq] using hc

end EntropyIncrements.Gauss
