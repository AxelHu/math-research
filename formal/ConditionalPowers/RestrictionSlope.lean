import ConditionalPowers.SlopeTransfer
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Differentiating the countably many conditional restrictions does not
lose lower local dimension. This is independent of the construction of
those restrictions and the preceding Fourier estimates. -/

noncomputable section
open MeasureTheory Metric Filter Topology Set Real
open scoped ENNReal

namespace ConditionalPowers.RestrictionSlope

open FibreMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [HasBesicovitchCovering X]

private theorem restrict_comparison (ν : Measure X) [IsFiniteMeasure ν] (S : Set X) :
    ∀ᵐ z ∂ν.restrict S, ∀ᶠ r : ℝ in 𝓝[>] 0,
      ν.real (ball z r) ≤ 2*(ν.restrict S).real (ball z (2*r)) := by
  filter_upwards [Besicovitch.ae_tendsto_measure_inter_div ν S] with z hz
  have hratio := hz.eventually_const_lt (show (2:ℝ≥0∞)⁻¹<1 by simp)
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
  filter_upwards [hratio,hpos] with r hr hp
  let U := closedBall z r
  let V := ball z (2*r)
  have cmp : ν U ≤ 2*(ν.restrict S) U := by
    by_cases hn : ν U=0
    · rw [hn]; exact zero_le _
    have h' := (ENNReal.le_div_iff_mul_le (Or.inl hn)
      (Or.inl (measure_ne_top ν U))).mp hr.le
    rw [Measure.restrict_apply measurableSet_closedBall,inter_comm]
    calc
      ν U = 2*((2:ℝ≥0∞)⁻¹ * ν U) := (ENNReal.mul_inv_cancel_left (by norm_num : (2:ℝ≥0∞)≠0) ENNReal.ofNat_ne_top).symm
      _ ≤ _ := mul_le_mul_right h' _
  have hf : (2:ℝ≥0∞)*(ν.restrict S) V ≠ ∞ := by
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top _ _)
  have he := ENNReal.toReal_mono hf
    ((measure_mono (ball_subset_closedBall : ball z r⊆U)).trans
    (cmp.trans (mul_le_mul_right (measure_mono (closedBall_subset_ball (show r<2*r by linarith))) _)))
  simpa only [measureReal_def,ENNReal.toReal_mul,ENNReal.toReal_ofNat] using he

omit [BorelSpace X] [SecondCountableTopology X] [HasBesicovitchCovering X] in
private lemma lower_from_eventual_power (ν : Measure X) [IsFiniteMeasure ν]
    {z : X} (hz : z ∈ ν.support) {d : ℝ}
    (h : ∀ b<d, ∀ᶠ r : ℝ in 𝓝[>] 0, ν.real (ball z r)≤r^b) :
    ∀ b<d, ∀ᶠ r : ℝ in 𝓝[>] 0, b<localSlope ν z r := by
  intro b hb
  obtain ⟨b',hb',hb''⟩ := exists_between hb
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r ∧ r<1 :=
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r from self_mem_nhdsWithin).and
      ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds)
  filter_upwards [h b' hb'',small] with r hr h₀
  have hν : 0<ν.real (ball z r) :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hz _ (ball_mem_nhds _ h₀.1)).ne'
      (measure_ne_top _ _)
  have hp := (log_le_log_iff hν (rpow_pos_of_pos h₀.1 _)).mpr hr
  rw [log_rpow h₀.1] at hp
  apply hb'.trans_le
  rw [localSlope,le_div_iff_of_neg (log_neg h₀.1 h₀.2)]
  exact hp

/-- If a countable full-mass cover has a given lower slope for each
restriction, the original finite measure has that lower slope. -/
theorem ae_lower_slope_of_countable_restrictions (ν : Measure X) [IsFiniteMeasure ν]
    (S : ℕ → Set X) (hs : ∀ n, MeasurableSet (S n))
    (cover : ∀ᵐ z ∂ν, ∃ n, z∈S n) (d : ℝ)
    (piece : ∀ n, ∀ᵐ z ∂ν.restrict (S n),
      ∀ b<d, ∀ᶠ r : ℝ in 𝓝[>] 0, b<localSlope (ν.restrict (S n)) z r) :
    ∀ᵐ z ∂ν, ∀ b<d, ∀ᶠ r : ℝ in 𝓝[>] 0, b<localSlope ν z r := by
  have prs : ∀ᵐ z ∂ν, ∀ n, z∈S n →
      (∀ᶠ r : ℝ in 𝓝[>] 0, ν.real (ball z r) ≤ 2*(ν.restrict (S n)).real (ball z (2*r))) ∧
      (∀ b<d, ∀ᶠ r : ℝ in 𝓝[>] 0, b<localSlope (ν.restrict (S n)) z r) := by
    rw [ae_all_iff]
    intro n
    exact (ae_restrict_iff' (hs n)).1 ((restrict_comparison ν (S n)).and (piece n))
  filter_upwards [prs,cover,Measure.support_mem_ae (μ:=ν)] with z hz hcov hsu
  obtain ⟨n,hn⟩ := hcov
  obtain ⟨hcmp,hpiece⟩ := hz n hn
  apply lower_from_eventual_power ν hsu
  intro b hb
  obtain ⟨b',hb',hb''⟩ := exists_between hb
  have scale : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have H : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine ⟨by simpa only [mul_zero] using H.const_mul (2:ℝ),?_⟩
    exact (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r from self_mem_nhdsWithin).mono fun r hr => by
      show 0<2*r; linarith
  have rpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
  have scale_lt := (scale.mono_right nhdsWithin_le_nhds).eventually_lt_const (zero_lt_one : (0:ℝ)<1)
  have hpref : Tendsto (fun r : ℝ => 2*2^b'*r^(b'-b)) (𝓝[>] 0) (𝓝 0) := by
    have H0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have H := H0.rpow_const (.inr (sub_nonneg.mpr hb'.le))
    rw [zero_rpow (sub_pos.mpr hb').ne'] at H
    simpa only [mul_zero] using H.const_mul (2*2^b')
  filter_upwards [hcmp,scale (hpiece b' hb''),rpos,scale_lt,hpref.eventually_lt_const zero_lt_one]
    with r hc h hp hl hsmall
  have hδ : 0<2*r := by linarith
  change b'<localSlope (ν.restrict (S n)) z (2*r) at h
  rw [localSlope,lt_div_iff_of_neg (log_neg hδ hl)] at h
  have hη : (ν.restrict (S n)).real (ball z (2*r)) ≤ (2*r)^b' := by
    rcases eq_or_lt_of_le (measureReal_nonneg (μ:=ν.restrict (S n)) (s:=ball z (2*r))) with e|e
    · exact e.symm.le.trans (rpow_nonneg hδ.le _)
    · refine ((log_le_log_iff e (rpow_pos_of_pos hδ _)).mp ?_)
      rw [log_rpow hδ]
      exact h.le
  refine hc.trans ((mul_le_mul_of_nonneg_left hη (by norm_num)).trans ?_)
  rw [mul_rpow (by norm_num) hp.le]
  have hpow : r^b' = r^(b'-b)*r^b := by rw [←rpow_add hp]; congr 1; ring
  rw [hpow,←mul_assoc,←mul_assoc]
  exact (mul_le_mul_of_nonneg_right hsmall.le (rpow_nonneg hp.le _)).trans_eq (one_mul _)

end ConditionalPowers.RestrictionSlope
