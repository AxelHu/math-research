import ConditionalPowers.MassPacking
import ConditionalPowers.BoxFibreCounts

/-! The upper conditional-local-dimension estimate from an exact
source, absolute continuity of the observation law and a disintegration
identity. No special self-similar or Fourier estimates are used here. -/

noncomputable section
open MeasureTheory Metric Filter Topology Set Real
open scoped ENNReal NNReal

namespace ConditionalPowers.UpperConditional

open FibreMeasure Coarea MassPacking BoxFibreCounts

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]

omit [BorelSpace X] in
private theorem upper_original (ν : Measure X) [IsFiniteMeasure ν] (s : Set X) {d : ℝ}
    (h : ∀ᵐ z ∂ν.restrict s, ∀ b>d, ∀ᶠ r : ℝ in 𝓝[>] 0,
      localSlope (ν.restrict s) z r<b) :
    ∀ᵐ z ∂ν.restrict s, ∀ b>d, ∀ᶠ r : ℝ in 𝓝[>] 0, localSlope ν z r<b := by
  filter_upwards [h, Measure.support_mem_ae (μ:=ν.restrict s)] with z hz hsup
  intro b hb
  have small : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r ∧ r<1 :=
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0<r from self_mem_nhdsWithin).and
      ((gt_mem_nhds (zero_lt_one : (0:ℝ)<1) : Iio (1:ℝ) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds)
  filter_upwards [hz b hb,small] with r hr hsmall
  have hpos : 0<(ν.restrict s).real (ball z r) :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hsup _ (ball_mem_nhds _ hsmall.1)).ne'
      (measure_ne_top _ _)
  have hm : (ν.restrict s).real (ball z r) ≤ ν.real (ball z r) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (Measure.restrict_le_self _)
  have logs := (log_le_log_iff hpos (hpos.trans_le hm)).mpr hm
  have slope_le : localSlope ν z r≤localSlope (ν.restrict s) z r := by
    unfold localSlope
    exact div_le_div_of_nonpos_of_le (log_neg hsmall.1 hsmall.2).le logs
  exact slope_le.trans_lt hr

/-- Given an exact-dimensional finite source, the conditional laws of an
absolutely continuous Lipschitz observation have upper local dimension
at most t-k. The hypotheses concerning the conditional laws are simply
that they are carried on their fibres and disintegrate the source. -/
theorem upper_conditional_of_exact_source {k : ℕ} {L : ℝ≥0}
    (μ : Measure X) [IsFiniteMeasure μ] (f : X → Fin k → ℝ) (hf : LipschitzWith L f)
    {t : ℝ} (ht : exactLocal μ t) (tk : (k:ℝ)≤t)
    (η : Measure (Fin k → ℝ)) (ac : η≪volume)
    (ν : (Fin k → ℝ) → Measure X) [∀ y, IsFiniteMeasure (ν y)]
    (carried : ∀ᵐ y ∂η, ∀ᵐ z ∂ν y, f z=y)
    (measurable_kernel : ∀ A : Set X, MeasurableSet A → Measurable (fun y => ν y A))
    (disintegrates : ∀ A : Set X, MeasurableSet A → (∫⁻ y, ν y A ∂η)=μ A) :
    ∀ᵐ y ∂η, ∀ᵐ z ∂ν y, ∀ b>t-k, ∀ᶠ r : ℝ in 𝓝[>] 0, localSlope (ν y) z r < b := by
  let d (m : ℕ) := t-k+1/((m:ℝ)+1)
  have hd (m : ℕ) : 0≤d m := by dsimp [d]; exact add_nonneg (sub_nonneg.mpr tk) (by positivity)
  have each (m : ℕ) : ∀ᵐ y ∂η, ∀ᵐ z ∂ν y, ∀ b>d m, ∀ᶠ r : ℝ in 𝓝[>] 0,
      localSlope (ν y) z r < b := by
    have tp : t<d m+k := by
      dsimp [d]
      linarith [show (0:ℝ)<1/((m:ℝ)+1) by positivity]
    obtain ⟨S,C,hS,hfull,hC,hcount⟩ := source_covers_of_exact μ ht tp
    have Smeas : MeasurableSet ((⋃ n, S n)ᶜ) := (MeasurableSet.iUnion hS).compl
    have null : μ ((⋃ n, S n)ᶜ)=0 := by
      have hfull' : ∀ᵐ z ∂μ, z∈⋃ n, S n := hfull.mono fun z h => mem_iUnion.mpr h
      exact ae_iff.mp hfull'
    have covered : ∀ᵐ y ∂η, (ν y) ((⋃ n, S n)ᶜ)=0 :=
      (lintegral_eq_zero_iff (measurable_kernel _ Smeas)).mp ((disintegrates _ Smeas).trans null)
    have p : ∀ᵐ y ∂η, ∀ n, ∀ᵐ z ∂(ν y).restrict (S n), ∀ b>d m, ∀ᶠ r : ℝ in 𝓝[>] 0,
        localSlope ((ν y).restrict (S n)) z r<b := by
      rw [ae_all_iff]
      intro n
      have C' : ∀ᵐ y ∂η, ∀ᵐ z ∂(ν y).restrict (S n), z∈fibre (S n) f y := by
        filter_upwards [carried] with y hy
        exact (ae_restrict_iff' (hS n)).2 (hy.mono (fun z hz hs => ⟨hs,hz⟩))
      exact ae_fibre_upper_local_slope hf.lipschitzOnWith (hd m) (C n) (hC n) (hcount n)
        η ac (fun y => (ν y).restrict (S n)) C'
    filter_upwards [covered,p] with y hy hy'
    have event : ∀ᵐ z ∂ν y, ∀ n, z∈S n → ∀ b>d m, ∀ᶠ r : ℝ in 𝓝[>] 0, localSlope (ν y) z r<b := by
      rw [ae_all_iff]
      intro n
      exact (ae_restrict_iff' (hS n)).1 (upper_original (ν y) (S n) (hy' n))
    have Hc : ∀ᵐ z ∂ν y, z∈⋃ n, S n := ae_iff.mpr hy
    filter_upwards [event,Hc] with z hz hZ
    obtain ⟨n,hn⟩ := mem_iUnion.mp hZ
    exact hz n hn
  have H : ∀ᵐ y ∂η, ∀ m : ℕ, ∀ᵐ z ∂ν y, ∀ b>d m, ∀ᶠ r : ℝ in 𝓝[>] 0,
      localSlope (ν y) z r < b := ae_all_iff.mpr each
  filter_upwards [H] with y hY
  have H' : ∀ᵐ z ∂ν y, ∀ m : ℕ, ∀ b>d m, ∀ᶠ r : ℝ in 𝓝[>] 0,
      localSlope (ν y) z r < b := ae_all_iff.mpr hY
  filter_upwards [H'] with z hZ
  intro b hb
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (show (0:ℝ)<b-(t-k) by linarith)
  apply hZ m b
  dsimp [d]
  linarith

end ConditionalPowers.UpperConditional
