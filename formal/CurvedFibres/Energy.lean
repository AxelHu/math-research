import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Linarith

/-!
# A small complement forces a large normalized moment

The volume factor is the supremum over the centres of radius-r balls.
For Lebesgue measure it is simply the volume of any such ball.
-/

open MeasureTheory Filter Set Topology Metric
open scoped ENNReal

noncomputable section

namespace CurvedFibres

variable {Y Ω : Type*} [MeasurableSpace Y] [MeasurableSpace Ω]

/-- Hölder with the second function equal to one on the testing set. -/
theorem mass_rpow_le {L : Measure Y} {g : Y → ℝ≥0∞}
    {p : ℝ} (hp : 1 < p) (hg : Measurable g) (A : Set Y) :
    (∫⁻ z in A, g z ∂L) ^ p ≤ (∫⁻ z, g z ^ p ∂L) * L A ^ (p - 1) := by
  have hpq := Real.HolderConjugate.conjExponent hp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (L.restrict A) hpq
    hg.aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_one] at h
  have hp0 : 0 < p := lt_trans zero_lt_one hp
  have hq0 : 0 < p.conjExponent := hpq.symm.pos
  have he : 1 / p.conjExponent * p = p - 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_eq_iff hq0.ne']
    linarith [hpq.mul_eq_add]
  have h₁ : 1 / p * p = (1 : ℝ) := div_mul_cancel₀ _ hp0.ne'
  apply le_trans (ENNReal.rpow_le_rpow h hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, he, h₁, ENNReal.rpow_one]
  exact mul_le_mul_left (lintegral_mono' Measure.restrict_le_self le_rfl) _

variable [MetricSpace Y]

def scaledMoment (L : Measure Y) (p r : ℝ) (g : Y → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ z, g z ^ p ∂L) * (⨆ y, L (closedBall y r)) ^ (p - 1)

/-- The second law on a cylinder gives the complement full mass. -/
theorem one_le_scaledMoment_mul {L : Measure Y} {g : Y → ℝ≥0∞}
    {p r : ℝ} (hp : 1 < p) (hg : Measurable g) {E : Set Y} {z : Y}
    (hB : L (closedBall z r) ≠ 0) (hB' : L (closedBall z r) ≠ ∞)
    (hmass : 1 ≤ ∫⁻ y in Eᶜ ∩ closedBall z r, g y ∂L) :
    1 ≤ scaledMoment L p r g *
      (L (Eᶜ ∩ closedBall z r) / L (closedBall z r)) ^ (p - 1) := by
  have hp' : 0 < p - 1 := sub_pos.mpr hp
  have h := (ENNReal.rpow_le_rpow hmass (zero_le_one.trans hp.le)).trans
    (mass_rpow_le hp hg _)
  rw [ENNReal.one_rpow] at h
  have hv : L (closedBall z r) ≤ ⨆ y, L (closedBall y r) :=
    le_iSup (fun y => L (closedBall y r)) z
  have hb : L (closedBall z r) ^ (p - 1) ≠ 0 :=
    (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB) hB').ne'
  have hb' := ENNReal.rpow_ne_top_of_nonneg hp'.le hB'
  unfold scaledMoment
  rw [ENNReal.div_rpow_of_nonneg _ _ hp'.le, ENNReal.div_eq_inv_mul, ← mul_assoc,
    mul_assoc _ _ (_⁻¹)]
  have hcan : 1 ≤ (⨆ y, L (closedBall y r)) ^ (p - 1) *
      (L (closedBall z r) ^ (p - 1))⁻¹ :=
    (ENNReal.mul_inv_cancel hb hb').symm.le.trans
      (mul_le_mul_left (ENNReal.rpow_le_rpow hv hp'.le) _)
  exact h.trans (mul_le_mul_left (le_mul_of_one_le_right' hcan) _)

/-- Finite liminf is enough, so no common subsequence is needed. -/
theorem not_vanishing_ratio {M R : ℕ → ℝ≥0∞} {a : ℝ} (ha : 0 < a)
    (hM : liminf M atTop < ∞)
    (hR : Tendsto R atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, 1 ≤ M n * R n ^ a) : False := by
  obtain ⟨b, hb, hb'⟩ := exists_between hM
  have hsmall := ENNReal.Tendsto.const_mul (hR.ennrpow_const a) (Or.inr hb'.ne)
  rw [ENNReal.zero_rpow_of_pos ha, mul_zero] at hsmall
  have hlarge := frequently_lt_of_liminf_lt (u := M) (f := atTop) (h := hb)
  obtain ⟨n, hnb, hn, hn'⟩ :=
    (hlarge.and_eventually (h.and (hsmall.eventually (gt_mem_nhds zero_lt_one)))).exists
  exact (not_le_of_gt hn') (hn.trans (mul_le_mul_left hnb.le _))

/-- The uniform mean bound implies the pointwise finite-liminf condition. -/
theorem ae_liminf_lt_top {P : Measure Ω} {M : ℕ → Ω → ℝ≥0∞}
    (hm : ∀ n, Measurable (M n)) {C : ℝ≥0∞} (hC : C < ∞)
    (h : ∀ n, ∫⁻ a, M n a ∂P ≤ C) :
    ∀ᵐ a ∂P, liminf (fun n => M n a) atTop < ∞ := by
  apply ae_lt_top (Measurable.liminf hm)
  have hu : liminf (fun n => ∫⁻ a, M n a ∂P) atTop ≤ C := by
    simpa only [liminf_const] using
      (liminf_le_liminf (u := fun n => ∫⁻ a, M n a ∂P) (v := fun _ => C)
        (Eventually.of_forall h) (f := atTop))
  exact (lt_of_le_of_lt ((lintegral_liminf_le hm).trans hu) hC).ne

end CurvedFibres
