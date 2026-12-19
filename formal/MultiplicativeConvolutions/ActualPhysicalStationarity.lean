import MultiplicativeConvolutions.ClockWordCylinder
import MultiplicativeConvolutions.PhysicalRenewalKernel

/-! Stationarity for the original signed Bernoulli-clock process, not
merely for a finite model or an abstract kernel with assumed balance. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualPhysicalStationarity

open MeasureTheory Set
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualRenewalWordMass
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.MultiArmIncomingBalance
open MultiplicativeConvolutions.SignedHaarStationarity
open MultiplicativeConvolutions.ClockOutgoingWeights
open MultiplicativeConvolutions.NormalizedClockStationarity
open MultiplicativeConvolutions.ClockActualWordCut
open MultiplicativeConvolutions.ClockWordCylinder
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.PhysicalRenewalKernel
open scoped Classical ENNReal BigOperators
variable {I : Type*} [Fintype I] {n : I→ℕ}

omit [Fintype I] in
theorem measurable_physical (s : ∀ i,Fin (n i)→ℝ) :
    Measurable (fun v : clockGroup s => embedState v.val) := by
  apply measurable_pi_lambda
  intro i
  have hp : Measurable (fun v : clockGroup s => v.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  exact hp.fst.prodMk (((measurable_of_countable signValue).comp hp.snd).mul
    (Real.continuous_exp.measurable.comp hp.fst.neg))

theorem actual_lintegral_eq_word_kernel (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|)
    (p : ∀ i,Fin (n i)→ℝ) (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hp : ∀ i j,0≤p i j) (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j))
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (K : ℕ) (t : ℝ) (v : clockGroup s) (hv : ∀ i,0≤delay s i v) (hK : t≤(K:ℝ)*a)
    (f : State I→ℝ≥0∞) :
    (∫⁻ x,f (advance s ha hA t (embedState v.val) x) ∂Measure.pi (fun i=>law (μ i))) =
      kernel s p K t (fun z=>f (embedState z.val)) v := by
  let P := Measure.pi (fun i=>law (μ i))
  let B := goodWords s t v K
  have hb x := actualCut_bound s ha hA K t v x hv hK
  obtain ⟨hcover,hdisj⟩ := goodWords_partition s ha hA K t v hb
  let F (x : Path n) := f (advance s ha hA t (embedState v.val) x)
  change ∫⁻ x,F x ∂P = _
  calc
    _ = ∑ w∈B,∫⁻ x in prefixCylinder w,F x ∂P := by
      have h := lintegral_biUnion_finset hdisj (fun w _=>measurable_prefixCylinder w) F (μ:=P)
      rw [hcover,Measure.restrict_univ] at h
      exact h
    _ = ∑ w∈B,(∏ i,ENNReal.ofReal (wordWeight (p i) (w i).val))*
        f (embedState (v+wordShift s t w).val) := by
      apply Finset.sum_congr rfl
      intro w hw
      have hm := measurable_prefixCylinder w
      have H : (∫⁻ x in prefixCylinder w,F x ∂P) =
          ∫⁻ _ in prefixCylinder w,f (embedState (v+wordShift s t w).val) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=P) hm] with x hx
        dsimp only [F]
        rw [actualWords_translation s hs ha hA K t v x (hb x),
          actualWords_eq_of_mem s ha hA K t v w hw x hx (hb x)]
      rw [H,lintegral_const,Measure.restrict_apply_univ,prefixCylinder_mass p μ hp hμ,mul_comm]
    _ = _ := by
      unfold kernel
      rw [show B=Finset.univ.filter (fun w => ∀ i,
        cutGuard (clockDuration (s i)) (delay s i v) t (w i).val) from rfl,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : ∀ i,cutGuard (clockDuration (s i)) (delay s i v) t (w i).val
      · simp only [if_pos hw,outgoingArm,if_pos (hw _)]
      · rw [if_neg hw]
        push Not at hw
        obtain ⟨i,hi⟩ := hw
        have hz : (∏ j,outgoingArm (p j) (clockDuration (s j)) (delay s j v) t (w j).val)=0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
        rw [hz,zero_mul]

theorem normalized_nonnegative_ae (s : ∀ i,Fin (n i)→ℝ) (p : ∀ i,Fin (n i)→ℝ)
    (U : Measure (clockGroup s)) :
    ∀ᵐ v ∂normalized s p U, ∀ i,0≤delay s i v := by
  apply ae_iff.mpr
  rw [normalized,Measure.smul_apply]
  have hz : U.withDensity (density s p) {v | ¬∀ i,0≤delay s i v}=0 := by
    rw [withDensity_apply_eq_zero (measurable_density s p)]
    have he : ({v | density s p v≠0} ∩ {v | ¬∀ i,0≤delay s i v})=∅ := by
      ext v
      simp only [Set.mem_inter_iff,Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      rintro ⟨h₁,h₂⟩
      exact h₁ (if_neg h₂)
    rw [he,measure_empty]
  rw [hz,smul_zero]

theorem original_physical_stationarity (s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j|)
    (p : ∀ i,Fin (n i)→ℝ) (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hp : ∀ i j,0≤p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j))
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (t : ℝ) (ht : 0≤t) (U : Measure (clockGroup s)) [U.IsAddHaarMeasure]
    (f : State I→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ v,∫⁻ x,f (advance s ha hA t (embedState v.val) x) ∂Measure.pi (fun i=>law (μ i))
      ∂normalized s p U) = ∫⁻ v,f (embedState v.val) ∂normalized s p U := by
  obtain ⟨N,hN⟩ := exists_nat_gt (t/a)
  have hNa : t<(N:ℝ)*a := (div_lt_iff₀ ha).mp hN
  have hKN : t<(N+1:ℝ)*a := hNa.trans (by nlinarith)
  have hKN' : t≤((N+1:ℕ):ℝ)*a := by exact_mod_cast hKN.le
  calc
    _ = ∫⁻ v,kernel s p (N+1) t (fun z=>f (embedState z.val)) v ∂normalized s p U := by
      apply lintegral_congr_ae
      filter_upwards [normalized_nonnegative_ae s p U] with v hv
      exact actual_lintegral_eq_word_kernel s hs p μ hp hμ ha hA (N+1) t v hv hKN' f
    _ = _ := normalized_stationary_integral s p hp hp1 ha hA N t ht hKN U _ (hf.comp (measurable_physical s))

end MultiplicativeConvolutions.ActualPhysicalStationarity
