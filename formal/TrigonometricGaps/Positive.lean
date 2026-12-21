import TrigonometricGaps.Strip

/-!
A positive lower bound on the open interval survives at the endpoints
by continuity of the finite sum. No endpoint moment is needed.
-/

noncomputable section
open Set MeasureTheory

namespace TrigonometricGaps.Exchange

variable {b L ε : ℝ} {μ : Measure ℝ} {f : ℂ → ℂ}

private def margin (L : ℝ) (f : ℂ → ℂ) (u : ℝ) : ℝ :=
  ‖f (point 0 u)‖ - (‖f (point L u)‖ + ‖f (point (-L) u)‖) / 2

private theorem margin_pos (hL : 0 < L) (hd : Dominates L f True) (u : ℝ) :
    0 < margin L f u := by
  obtain ⟨a, ha, he, h⟩ := hd u
  have hp := (h L (abs_of_pos hL)).2 trivial
  have hm := (h (-L) (by rw [abs_neg, abs_of_pos hL])).2 trivial
  unfold margin point
  rw [show pole 0 = 0 by simp [pole], add_zero, he, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha]
  linarith

private theorem combine_bound (he : |ε| = 1) (c p m : ℂ) :
    c.re - (‖p‖ + ‖m‖) / 2 ≤ (combine ε c p m).re := by
  have h := (neg_le_abs _).trans (Complex.abs_re_le_norm ((ε : ℂ) / 2 * (p+m)))
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, he] at h
  rw [combine, Complex.add_re]
  norm_num at h ⊢
  linarith [norm_add_le p m]

private theorem sample_middle (hd : Dominates L f True) (x u : ℝ) :
    (sample 0 f x u).re = ‖f (point 0 u)‖ * Real.exp (u * x) := by
  obtain ⟨a, ha, h, _⟩ := hd u
  have e : point 0 u = (u : ℂ) := by simp [point, pole]
  rw [sample, e, h, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]

private theorem density_bound (hd : Dominates L f True) (hL : 0 < L)
    (he : |ε| = 1) {x : ℝ} (hx : x ∈ Ioo (-b) b) (u : ℝ) :
    margin L f u * Real.exp (-b * |u|) ≤ (density L ε f x u).re := by
  have hx' : |x| ≤ b := (abs_lt.mpr hx).le
  have hu : -(u*x) ≤ |u| * b :=
    (neg_le_abs _).trans ((abs_mul u x).le.trans (mul_le_mul_of_nonneg_left hx' (abs_nonneg _)))
  have hd' := combine_bound he (sample 0 f x u) (sample L f x u) (sample (-L) f x u)
  rw [sample_middle hd, norm_sample, norm_sample] at hd'
  apply le_trans (b := margin L f u * Real.exp (u*x))
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (margin_pos hL hd u).le
  · unfold density margin
    convert hd' using 1
    ring

private theorem margin_integrable (hb : 0 < b) (hL : 0 < L)
    (hr : Ready μ b L f) :
    Integrable (fun u => margin L f u * Real.exp (-b * |u|)) μ := by
  have h (t : ℝ) (ht : strip L t) : Integrable (fun u => ‖f (point t u)‖) μ := by
    simpa only [sample, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      using (hr t ht 0 ⟨by linarith, hb⟩).norm
  have hi : Integrable (margin L f) μ :=
    (h 0 (middle L)).sub (((h _ (upper hL)).add (h _ (lower hL))).div_const 2)
  have hm : AEStronglyMeasurable (fun u => Real.exp (-b * |u|)) μ := by fun_prop
  apply hi.norm.mono' (hi.aestronglyMeasurable.mul hm)
  filter_upwards with u
  rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (abs_nonneg _)))

theorem Realizes.positive {A : Set ℝ} (h : Realizes μ b L ε A True)
    (hμ : μ ≠ 0) (hb : 0 < b) (hL : 0 < L) (he : |ε| = 1) :
    ∃ Q, Band A Q ∧ ∀ x ∈ Icc (-b) b, 0 < (Q x).re := by
  obtain ⟨f, hr, hd, Q, hQ, heq⟩ := h
  let v := fun u => margin L f u * Real.exp (-b * |u|)
  have hv (u : ℝ) : 0 < v u := mul_pos (margin_pos hL hd u) (Real.exp_pos _)
  have hi : Integrable v μ := margin_integrable hb hL hr
  have hv' : 0 < ∫ u, v u ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun u => (hv u).le) hi,
      show Function.support v = univ from Set.eq_univ_of_forall (fun u => (hv u).ne')]
    exact Measure.measure_univ_pos.mpr hμ
  have hsub : Ioo (-b) b ⊆ {x | (∫ u, v u ∂μ) ≤ (Q x).re} := by
    intro x hx
    change (∫ u, v u ∂μ) ≤ (Q x).re
    rw [← heq hx, ← hr.integral_eq hL ε hx]
    have hdens := hr.density_integrable hL ε hx
    have hreal : (∫ u, (density L ε f x u).re ∂μ) = (∫ u, density L ε f x u ∂μ).re :=
      integral_re hdens
    rw [← hreal]
    exact integral_mono hi hdens.re (density_bound hd hL he hx)
  have hc := closure_minimal hsub (isClosed_le continuous_const
    (Complex.continuous_re.comp hQ.continuous))
  rw [closure_Ioo (show -b ≠ b by linarith)] at hc
  exact ⟨Q, hQ, fun _ hx => hv'.trans_le (hc hx)⟩

end TrigonometricGaps.Exchange
