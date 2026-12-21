import SemigroupLimits.AnalyticClip
import SemigroupLimits.PhaseChoice

/-!
# An explicit two-sided inverse estimate

The one-sided argument is applied to the polynomial or its conjugate.
The lower estimate needs only a fourth-moment bound for each half of
the escaping Fourier spectrum. The bound may be checked separately.
-/

namespace SemigroupLimits

noncomputable section
open Set MeasureTheory
open scoped ComplexConjugate

theorem Modes.one_side {B : ℤ} (hB : 0 ≤ B) {W V : Wave}
    (hW : Modes (Ioi B) W) (hV : Modes (Iic B) V)
    {R : ℝ} (hR : 0 < R) (h4 : 8 * fourth W ≤ R^2 * energy W) (z : ℂ) :
    ∃ f, GapDensity B f ∧ energy W ≤ 8 * R * ‖avg ((W + V)*f) - z‖ := by
  obtain ⟨F, hA, hF, hm, hpair⟩ := hW.bounded_clip hR h4
  obtain ⟨f, hf, hdetect⟩ := hF.detect hB hA hR hm (W + V) z
  rw [add_mul, avg_add, hF V hV, add_zero] at hdetect
  exact ⟨f, hf, by linarith⟩

theorem Modes.one_side_squared {B : ℤ} (hB : 0 ≤ B) {W V : Wave}
    (hW : Modes (Ioi B) W) (hV : Modes (Iic B) V)
    {K : ℝ} (hK : 0 < K) (h4 : fourth W ≤ K * (energy W)^2) (z : ℂ) :
    ∃ f, GapDensity B f ∧ energy W ≤ 512 * K * ‖avg ((W + V)*f) - z‖^2 := by
  rcases (energy_nonneg W).eq_or_lt with hz | he
  · exact ⟨1, .constant B, by rw [← hz]; positivity⟩
  let R := Real.sqrt (8 * K * energy W)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hsq : R^2 = 8 * K * energy W := Real.sq_sqrt (by positivity)
  have ht : 8 * fourth W ≤ R^2 * energy W := by rw [hsq]; linarith
  obtain ⟨f, hf, hd⟩ := hW.one_side hB hV hR ht z
  refine ⟨f, hf, ?_⟩
  have h := pow_le_pow_left₀ he.le hd 2
  rw [mul_pow, mul_pow, hsq] at h
  apply le_of_mul_le_mul_left _ he
  linarith

@[simp] theorem energy_star (G : Wave) : energy (star G) = energy G := by
  simp [energy]

@[simp] theorem fourth_star (G : Wave) : fourth (star G) = fourth G := by
  simp [fourth]

theorem energy_split {B : ℤ} {U L : Wave} (hU : Modes (Ioi B) U)
    (hL : Modes (Iio B) L) : energy (U+L) = energy U + energy L := by
  have hs : Modes (Ioi (-B)) (star L) := hL.conjugate fun _ hi =>
    mem_Ioi.mpr (neg_lt_neg (mem_Iio.mp hi))
  have hp : Modes (Ioi 0) (U * star L) := hU.mul hs (by
    intro i hi j hj
    rw [mem_Ioi] at hi hj ⊢
    omega)
  have h₁ := hp.avg_eq_zero (by simp)
  have h₂ : avg (L * star U) = 0 := by
    rw [show L * star U = star (U * star L) by rw [star_mul, star_star],
      avg_star, h₁, map_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add]
  change ((∫ x, ‖(U+L) x‖ ^ 2 ∂haar : ℝ) : ℂ) = (∫ x, ‖U x‖ ^ 2 ∂haar : ℝ) +
    ((∫ x, ‖L x‖ ^ 2 ∂haar : ℝ) : ℂ)
  rw [← normSq_mean, ← normSq_mean, ← normSq_mean,
    star_add, add_mul, mul_add, mul_add, avg_add, avg_add, avg_add, h₁, h₂, add_zero, zero_add]

/-- The lower half of the dual estimate, with explicit constant, including
a free target and both signs of frequency. -/
theorem dual_lower {B : ℤ} (hB : 0 ≤ B) {U L D : Wave}
    (hU : Modes (Ioi B) U) (hL : Modes (Iio (-B)) L) (hD : Modes (Icc (-B) B) D)
    {K : ℝ} (hK : 0 < K) (h₁ : fourth U ≤ K * (energy U)^2)
    (h₂ : fourth L ≤ K * (energy L)^2) (z : ℂ) :
    ∃ f, GapDensity B f ∧
      energy (U+L) ≤ 1024 * K * ‖avg ((U+L+D)*f) - z‖^2 := by
  have hL' : Modes (Iio B) L := hL.mono (by
    intro j hj
    rw [mem_Iio] at hj ⊢
    omega)
  rw [energy_split hU hL']
  rcases le_total (energy L) (energy U) with h | h
  · have hv : Modes (Iic B) (L+D) :=
      .add (hL'.mono fun _ hi => mem_Iic.mpr (mem_Iio.mp hi).le)
        (hD.mono fun _ hi => mem_Iic.mpr (mem_Icc.mp hi).2)
    obtain ⟨f, hf, hh⟩ := hU.one_side_squared hB hv hK h₁ z
    rw [← add_assoc] at hh
    exact ⟨f, hf, by linarith⟩
  · have hu : Modes (Ioi B) (star L) := hL.conjugate (by
      intro j hj
      rw [mem_Iio] at hj
      rw [mem_Ioi]
      omega)
    have hv : Modes (Iic B) (star U + star D) := by
      apply Modes.add
      · apply hU.conjugate
        intro j hj
        rw [mem_Ioi] at hj
        rw [mem_Iic]
        omega
      · apply hD.conjugate
        intro j hj
        rw [mem_Icc] at hj
        rw [mem_Iic]
        omega
    obtain ⟨f, hf, hh⟩ := hu.one_side_squared hB hv hK (by simpa using h₂) (conj z)
    have heq : (star L + (star U + star D))*f = star ((U+L+D)*f) := by
      rw [star_mul, hf.real, star_add, star_add]
      ac_rfl
    rw [energy_star, heq, avg_star, ← map_sub, Complex.norm_conj] at hh
    exact ⟨f, hf, by linarith⟩

end
end SemigroupLimits
