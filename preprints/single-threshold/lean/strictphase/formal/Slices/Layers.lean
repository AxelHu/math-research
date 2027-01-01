import Slices.Parameters

/-! # From equality off a small set to an infinite mass profile -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Slices
open FlagRecovery.Barrier Heights

section Layers

open scoped BoundedContinuousFunction
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}

def totalDensity (G : ℕ → X → ℝ≥0∞) (x : X) := ⨆ n, G n x

structure Layers (ν μ : Measure X) (K : Set X) (G : ℕ → X → ℝ≥0∞) : Prop where
  meas : ∀ n, Measurable (G n)
  mono : Monotone G
  trace : Trace ν μ K (fun n ↦ ν.withDensity (G n))
  squares : ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ n, (∫⁻ x, G n x ^ 2 ∂ν) ≤ D * toll n

section Apply

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (B : Measure F) [IsFiniteMeasure B]

omit [NormedSpace ℝ F] [FiniteDimensional ℝ F] [BorelSpace F]
    [ν.IsAddHaarMeasure] [IsFiniteMeasure B] in
lemma density_mono {C : Measure F} (h : B ≤ C) : density ν B ≤ density ν C := by
  intro x
  exact liminf_le_liminf (Eventually.of_forall fun n ↦ ENNReal.div_le_div_right
    (Measure.le_iff'.mp h (closedBall x (rad n))) _)

theorem from_bill {C : ℕ → Measure F} {η : Measure F} {U : Set F}
    (ht : Trace ν η U C) {D : ℝ≥0∞} (hD : D ≠ ∞) (hb : ∀ n, bill ν (C n) ≤ D * toll n) :
    Layers ν η U (fun n ↦ density ν (C n)) := by
  haveI := ht.finite
  have ha (n) : C n ≪ ν := absolutely ν (C n)
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top hD ENNReal.ofReal_ne_top) (hb n))
  refine ⟨fun n ↦ density_meas ν _,fun i j hij ↦ density_mono ν _ (ht.ordered hij),?_,
    ⟨D,hD,fun n ↦ (energy_le ν _).trans (hb n)⟩⟩
  simp only [law ν _ (ha _)]
  exact ht

end Apply

variable (g : Layers ν μ K G)

include g

lemma total_meas : Measurable (totalDensity G) := Measurable.iSup g.meas

omit [MetricSpace X] [MeasurableSpace X] g in
lemma level_le (x : X) (n : ℕ) : G n x ≤ totalDensity G x := le_iSup (fun j ↦ G j x) n

omit [MetricSpace X] g in
lemma density_mass (ν : Measure X) (f : X → ℝ≥0∞) : (∫⁻ x, f x ∂ν) = ν.withDensity f univ := by
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]

lemma finite_level (n : ℕ) : (∫⁻ x, G n x ∂ν) ≠ ∞ := by
  haveI := g.trace.finite n
  rw [density_mass]
  exact measure_ne_top _ _

end Layers

section Stability

open scoped BoundedContinuousFunction
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
variable [SigmaFinite ν] (g : Layers ν μ K G)

include g

lemma stable (n : ℕ) :
    ∃ E, MeasurableSet E ∧ ν E ≤ ENNReal.ofReal (exp (-(n:ℝ))*ν.real K) ∧
      ∀ᵐ x ∂ν, x ∉ E → totalDensity G x = G n x := by
  obtain ⟨E,he,hv,h⟩ := g.trace.confined n
  refine ⟨E,he,hv,?_⟩
  have hm (m : ℕ) : ∀ᵐ x ∂ν, x ∉ E → G m x ≤ G n x := by
    rcases le_total m n with hle|hle
    · exact ae_of_all _ fun x _ ↦ g.mono hle x
    have hu : (ν.withDensity (G m)).restrict Eᶜ = (ν.withDensity (G n)).restrict Eᶜ := by
      ext F hf
      rw [Measure.restrict_apply hf,Measure.restrict_apply hf]
      exact h m hle _ (hf.inter he.compl) inter_subset_right
    rw [restrict_withDensity he.compl,restrict_withDensity he.compl] at hu
    have hw := (withDensity_eq_iff_of_sigmaFinite (g.meas m).aemeasurable
      (g.meas n).aemeasurable).mp hu
    exact (ae_restrict_iff' he.compl).mp (hw.mono fun _ hx ↦ hx.le)
  filter_upwards [ae_all_iff.mpr hm] with x hx ho
  exact le_antisymm (iSup_le fun m ↦ hx m ho) (level_le x n)

theorem exceptional (n : ℕ) :
    ν {x | totalDensity G x ≠ G n x} ≤ ENNReal.ofReal (exp (-(n:ℝ))*ν.real K) := by
  obtain ⟨E,_,hv,h⟩ := stable g n
  refine (measure_mono_ae ?_).trans hv
  filter_upwards [h] with x hx
  exact fun hn ↦ by_contra fun ho ↦ hn (hx ho)

theorem finite_density : ∀ᵐ x ∂ν, totalDensity G x ≠ ∞ := by
  have ht := ENNReal.tendsto_ofReal
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mul_const (ν.real K))
  rw [zero_mul,ENNReal.ofReal_zero] at ht
  rw [ae_iff]
  refine le_antisymm ?_ bot_le
  refine ge_of_tendsto ht (Eventually.of_forall fun n ↦ ?_)
  refine (measure_mono_ae ?_).trans (exceptional g n)
  filter_upwards [ae_lt_top (g.meas n) (finite_level g n)] with x hx
  exact fun h he ↦ h (he.trans_ne hx.ne)

omit [SigmaFinite ν] in
lemma supported : ∀ᵐ x ∂ν, totalDensity G x ≠ 0 → x ∈ K := by
  have h (n : ℕ) : ∀ᵐ x ∂ν, G n x ≠ 0 → x ∈ K :=
    (ae_withDensity_iff (g.meas n)).mp (g.trace.stays n)
  filter_upwards [ae_all_iff.mpr h] with x hx hn
  by_contra hk
  exact hn (le_antisymm (iSup_le fun n ↦ (not_not.mp (mt (hx n) hk)).le) bot_le)

end Stability

section Growth

open scoped BoundedContinuousFunction
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν μ : Measure X} {K : Set X} {G : ℕ → X → ℝ≥0∞}
variable (g : Layers ν μ K G)
include g

theorem masses :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
      |(∫⁻ x, G n x ∂ν).toReal - (n:ℝ)| ≤ C := by
  haveI := g.trace.prob
  obtain ⟨C,hC,h⟩ := g.trace.test
  refine ⟨C,hC,fun n hn ↦ ?_⟩
  let f := BoundedContinuousFunction.const X (1:ℝ)
  have hf : ‖f‖ ≤ 1 := (BoundedContinuousFunction.norm_const_le _).trans_eq norm_one
  have hl : Osc K 1 f :=
    ⟨zero_le_one,fun _ _ _ _ ↦ by simp only [f,BoundedContinuousFunction.const_apply,
      sub_self,abs_zero,one_mul]; exact dist_nonneg⟩
  have hh := h n hn f hf hl
  simp only [f,BoundedContinuousFunction.const_apply,integral_const,smul_eq_mul,
    probReal_univ,mul_one] at hh
  rw [density_mass]
  exact hh

theorem infinite : (∫⁻ x, totalDensity G x ∂ν) = ∞ := by
  by_contra he
  obtain ⟨C,hC,h⟩ := masses g
  obtain ⟨n,hn⟩ := exists_nat_gt ((∫⁻ x, totalDensity G x ∂ν).toReal+C)
  have hp : 0 < n := by
    have ht := (add_nonneg ENNReal.toReal_nonneg hC).trans_lt hn
    exact_mod_cast ht
  have hu := ENNReal.toReal_mono he (lintegral_mono fun x ↦ level_le (G := G) x n)
  linarith only [hu,hn,(abs_le.mp (h n hp)).1]

theorem nonzero : 0 < ν {x | totalDensity G x ≠ 0} := by
  by_contra! he
  have hz : totalDensity G =ᶠ[ae ν] 0 := by
    rw [EventuallyEq,ae_iff]
    exact le_antisymm he bot_le
  have hh := (infinite g).symm.trans (lintegral_congr_ae hz)
  simp at hh

end Growth

end Slices
end
