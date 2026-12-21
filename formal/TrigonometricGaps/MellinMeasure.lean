import TrigonometricGaps.MellinBounds

/-!
The normalized density is P(1) exp(mu/2) / P(exp u).  The variable
t ranges over (-m/2,m/2) and w = t + m/2 over (0,m).
-/

noncomputable section
open Real Set MeasureTheory
open scoped ENNReal

namespace TrigonometricGaps.Mellin

def half (B : Finset ℝ) : ℝ := B.card / 2

def weight (B : Finset ℝ) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ratio B u * exp (half B * u))

def law (B : Finset ℝ) : Measure ℝ := volume.withDensity (weight B)

def moment (B : Finset ℝ) (t : ℝ) : ℝ := ∫ u, exp (u*t) ∂law B

variable {B : Finset ℝ} {t : ℝ}

theorem Symmetric.half_pos (hB : Symmetric B) : 0 < half B := by
  have hc := Finset.card_pos.mpr hB.ne
  unfold half
  positivity

theorem inside (ht : t ∈ Ioo (-half B) (half B)) :
    0 < t + half B ∧ t + half B < B.card := by
  unfold half at *
  constructor <;> linarith [ht.1,ht.2]

theorem Symmetric.weight_meas (hB : Symmetric B) : Measurable (weight B) :=
  (hB.ratio_cont.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id'))).measurable.ennreal_ofReal

private theorem weight_finite (B : Finset ℝ) :
    ∀ᵐ u : ℝ, weight B u < ⊤ :=
  Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

private theorem change_weight (hB : Symmetric B) (t u : ℝ) :
    (weight B u).toReal • exp (u*t) = ratio B u * exp ((t + half B)*u) := by
  rw [weight, ENNReal.toReal_ofReal (mul_pos (hB.ratio_pos u) (exp_pos _)).le,
    smul_eq_mul, mul_assoc, ← Real.exp_add]
  ring_nf

theorem Symmetric.has_moments (hB : Symmetric B) {t : ℝ}
    (ht : t ∈ Ioo (-half B) (half B)) : Integrable (fun u => exp (u*t)) (law B) := by
  rw [law, integrable_withDensity_iff_integrable_smul' hB.weight_meas (weight_finite B)]
  simp_rw [change_weight hB]
  exact hB.integrable (inside ht).1 (inside ht).2

theorem Symmetric.moment_eq (hB : Symmetric B) (t : ℝ) :
    moment B t = ∫ u, ratio B u * exp ((t + half B)*u) := by
  rw [moment, law, integral_withDensity_eq_integral_toReal_smul
    hB.weight_meas (weight_finite B)]
  simp_rw [change_weight hB]

theorem Symmetric.moment_pos (hB : Symmetric B) (ht : t ∈ Ioo (-half B) (half B)) :
    0 < moment B t := by
  rw [hB.moment_eq]
  have hp (u : ℝ) : 0 < ratio B u * exp ((t + half B)*u) :=
    mul_pos (hB.ratio_pos u) (exp_pos _)
  rw [integral_pos_iff_support_of_nonneg (fun u => (hp u).le)
    (hB.integrable (inside ht).1 (inside ht).2),
    show Function.support (fun u => ratio B u * exp ((t + half B)*u)) = univ from
      Set.eq_univ_of_forall (fun u => (hp u).ne')]
  simp

theorem Symmetric.law_ne (hB : Symmetric B) : law B ≠ 0 := by
  intro he
  have hp := hB.moment_pos (t := 0) ⟨neg_lt_zero.mpr hB.half_pos,hB.half_pos⟩
  rw [moment, he, integral_zero_measure] at hp
  exact lt_irrefl _ hp

end TrigonometricGaps.Mellin
