import MultiplicativeConvolutions.ClockEntropyAzuma

/-! A lower bound on the genuine one-step conditional means of bounded
adapted calendar information gives an exponential lower-tail estimate. -/
noncomputable section
namespace MultiplicativeConvolutions.PredictableCalendarDrift
open Set Filter MeasureTheory ProbabilityTheory Finset
open MultiplicativeConvolutions.ClockEntropyAzuma
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (Z : ℕ→Ω→ℝ)

def drift : ℕ→Ω→ℝ
  | 0 => fun _=>∫ x,Z 0 x ∂μ
  | n+1 => μ[Z (n+1) | ℱ n]

def deficit (n : ℕ) : Ω→ℝ := drift μ ℱ Z n-Z n

omit [StandardBorelSpace Ω] [IsProbabilityMeasure μ] in
theorem drift_stronglyAdapted : StronglyAdapted ℱ (drift μ ℱ Z) := by
  intro i
  cases i with
  | zero => exact stronglyMeasurable_const
  | succ i => exact stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ i))

theorem bounded_predictable_drift_lower_tail
    (hAd : StronglyAdapted ℱ Z) {B : ℝ≥0} (hB : ∀ i,∀ᵐ x ∂μ,Z i x∈Icc (0:ℝ) B)
    {v δ : ℝ} (hδ : 0≤δ) (hv0 : v≤∫ x,Z 0 x ∂μ)
    (hv : ∀ i,∀ᵐ x ∂μ,v≤(μ[Z (i+1) | ℱ i]) x) (n : ℕ) :
    μ.real {x | ∑ i∈Finset.range n,Z i x≤(v-δ)*n} ≤
      Real.exp (-(δ*n)^2/(2*n*(B:ℝ)^2)) := by
  let Y := deficit μ ℱ Z
  have hIZ (i : ℕ) : Integrable (Z i) μ :=
    Integrable.of_mem_Icc 0 B (((hAd i).mono (ℱ.le i)).measurable.aemeasurable) (hB i)
  have hBdrift (i : ℕ) : ∀ᵐ x ∂μ,drift μ ℱ Z i x∈Icc (0:ℝ) B := by
    cases i with
    | zero =>
      have hlo : 0≤∫ x,Z 0 x ∂μ :=
        integral_nonneg_of_ae ((hB 0).mono (fun _ hx=>hx.1))
      have hhi : (∫ x,Z 0 x ∂μ)≤(B:ℝ) := by
        have H := integral_mono_ae (hIZ 0) (integrable_const (B:ℝ))
          ((hB 0).mono (fun _ hx=>hx.2))
        simpa only [integral_const,probReal_univ,one_smul] using H
      exact Eventually.of_forall (fun _=>⟨hlo,hhi⟩)
    | succ i =>
      have hl : 0≤ᵐ[μ] μ[Z (i+1) | ℱ i] :=
        condExp_nonneg ((hB (i+1)).mono (fun _ hx=>hx.1))
      have hh := condExp_mono (m:=ℱ i) (hIZ (i+1)) (integrable_const (B:ℝ))
        ((hB (i+1)).mono (fun _ hx=>hx.2))
      rw [condExp_const (ℱ.le i)] at hh
      filter_upwards [hl,hh] with x h₁ h₂
      exact ⟨h₁,h₂⟩
  have hBY (i : ℕ) : ∀ᵐ x ∂μ,Y i x∈Icc (-(B:ℝ)) B := by
    filter_upwards [hBdrift i,hB i] with x hd hz
    exact ⟨by change -(B:ℝ)≤drift μ ℱ Z i x-Z i x; linarith [hd.1,hz.2],
      by change drift μ ℱ Z i x-Z i x≤B; linarith [hd.2,hz.1]⟩
  have hAY : StronglyAdapted ℱ Y := fun i=>(drift_stronglyAdapted μ ℱ Z i).sub (hAd i)
  have hY0 : (∫ x,Y 0 x ∂μ)=0 := by
    change (∫ x,(∫ y,Z 0 y ∂μ)-Z 0 x ∂μ)=0
    rw [integral_sub (integrable_const _) (hIZ 0),integral_const,probReal_univ,one_smul,sub_self]
  have hYC (i : ℕ) : μ[Y (i+1) | ℱ i]=ᵐ[μ] (fun _=>0) := by
    change μ[(μ[Z (i+1) | ℱ i])-Z (i+1) | ℱ i]=ᵐ[μ] (fun _=>0)
    filter_upwards [condExp_sub (integrable_condExp (μ:=μ) (m:=ℱ i) (f:=Z (i+1))) (hIZ (i+1)) (ℱ i),
      condExp_condExp_of_le (le_rfl : (ℱ i:MeasurableSpace Ω)≤ℱ i) (ℱ.le i) (f:=Z (i+1))]
      with x hs hEq
    rw [hs]
    change (μ[μ[Z (i+1) | ℱ i] | ℱ i]) x-(μ[Z (i+1) | ℱ i]) x=0
    rw [hEq,sub_self]
  have H := actual_bounded_increments_azuma hAY hBY hY0 hYC n (mul_nonneg hδ (Nat.cast_nonneg n))
  have hlo (i : ℕ) : ∀ᵐ x ∂μ,v≤drift μ ℱ Z i x := by
    cases i with
    | zero => exact Eventually.of_forall (fun _=>hv0)
    | succ i => exact hv i
  have hlall : ∀ᵐ x ∂μ,∀ i,v≤drift μ ℱ Z i x := ae_all_iff.mpr hlo
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) H
  filter_upwards [hlall] with x hx
  intro hsmall
  have hsum : (n:ℝ)*v≤∑ i∈Finset.range n,drift μ ℱ Z i x := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=Finset.range n) (fun i _=>hx i))
  change δ*(n:ℝ)≤∑ i∈Finset.range n,(drift μ ℱ Z i x-Z i x)
  rw [Finset.sum_sub_distrib]
  change ∑ i∈Finset.range n,Z i x≤(v-δ)*(n:ℝ) at hsmall
  linarith

end MultiplicativeConvolutions.PredictableCalendarDrift
