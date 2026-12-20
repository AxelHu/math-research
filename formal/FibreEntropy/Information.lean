import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Finite observations under an arbitrary probability measure

We use the convention 0 log 0 = 0. No countability assumption on the
sample space is needed. Each observation has a finite alphabet and
measurable fibres.
-/

open MeasureTheory Real Filter

namespace FibreEntropy
noncomputable section

variable {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → α}

def Observation (f : Ω → α) : Prop := ∀ i, MeasurableSet {x | f x = i}

def mass (μ : Measure Ω) (f : Ω → α) (i : α) : ℝ := μ.real {x | f x = i}

def entropy (μ : Measure Ω) (f : Ω → α) : ℝ :=
  ∑ i, mass μ f i * (-log (mass μ f i))

omit [Fintype α] in
theorem mass_nonneg (μ : Measure Ω) (f : Ω → α) (i : α) :
    0 ≤ mass μ f i := measureReal_nonneg

omit [MeasurableSpace Ω] in
theorem expand_label (f : Ω → α) (c : α → ℝ) :
    (fun x => c (f x)) = fun x =>
      ∑ i, ({y | f y = i} : Set Ω).indicator (fun _ => c i) x := by
  classical
  funext x
  simp [Set.indicator_apply]

theorem Observation.integrable (hf : Observation f) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : α → ℝ) :
    Integrable (fun x => c (f x)) μ := by
  rw [expand_label]
  exact integrable_finset_sum _ fun i _ => (integrable_const _).indicator (hf i)

theorem Observation.integral (hf : Observation f) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : α → ℝ) :
    (∫ x, c (f x) ∂μ) = ∑ i, mass μ f i * c i := by
  rw [show (fun x => c (f x)) = _ from expand_label f c]
  rw [integral_finset_sum _ (fun i _ => (integrable_const _).indicator (hf i))]
  exact Finset.sum_congr rfl fun i _ => integral_indicator_const _ (hf i)

theorem Observation.sum_mass (hf : Observation f) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : ∑ i, mass μ f i = 1 := by
  simpa using (hf.integral μ (fun _ => 1)).symm

theorem Observation.entropy_eq (hf : Observation f) (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    entropy μ f = ∫ x, -log (mass μ f (f x)) ∂μ :=
  (hf.integral μ (fun i => -log (mass μ f i))).symm

theorem mass_positive_ae (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → α) :
    ∀ᵐ x ∂μ, 0 < mass μ f (f x) := by
  have he : ∀ᵐ x ∂μ, ∀ i, f x = i → 0 < mass μ f i := by
    rw [ae_all_iff]
    intro i
    by_cases h : 0 < mass μ f i
    · exact Eventually.of_forall (fun _ _ => h)
    · have hz : μ.real {x | f x = i} = 0 :=
        le_antisymm (le_of_not_gt h) (mass_nonneg μ f i)
      rw [ae_iff]
      simpa [h] using ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz)
  exact he.mono fun x hx => hx (f x) rfl

theorem gibbs_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 < p → 0 < q) :
    p*(-log p) ≤ p*(-log q) + (q-p) := by
  rcases hp.eq_or_lt with h|h
  · subst p
    simpa using hq
  · have hu := Real.log_le_sub_one_of_pos (div_pos (hs h) h)
    rw [Real.log_div (hs h).ne' h.ne'] at hu
    have hv := mul_le_mul_of_nonneg_right hu h.le
    rw [sub_mul (q / p), div_mul_cancel₀ _ h.ne'] at hv
    linarith

theorem Observation.cross_entropy (hf : Observation f)
    {w : α → ℝ} (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (hp : ∀ᵐ x ∂μ, 0 < w (f x)) :
    entropy μ f ≤ ∫ x, -log (w (f x)) ∂μ := by
  have he : ∀ i, 0 < mass μ f i → 0 < w i := by
    intro i hi
    by_contra hn
    rw [ae_iff] at hp
    have hm : μ {x | f x = i} = 0 :=
      measure_mono_null (fun x hx => by change f x = i at hx; simpa [hx] using hn) hp
    exact hi.ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hm)
  rw [hf.integral μ (fun i => -log (w i))]
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    gibbs_term (mass_nonneg μ f i) (hw i) (he i)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hf.sum_mass] at h
  exact h.trans (add_le_of_nonpos_right (sub_nonpos.mpr hs))

end
end FibreEntropy
