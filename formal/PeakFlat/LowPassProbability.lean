import PeakFlat.LowPassSchwartz
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! A genuine low-pass probability, with a strictly positive
uniform lower density on every prescribed compact ball. -/
noncomputable section
namespace PeakFlat.LowPassProbability
open Real Complex MeasureTheory Measure Set Metric SchwartzMap LowPassSchwartz
open scoped FourierTransform RealInnerProductSpace ComplexConjugate ENNReal NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem densityCore_integrable (f : 𝓢(V,ℂ)) : Integrable (densityCore f) := by
  let g : 𝓢(V,ℂ) := 𝓕 f
  have hI : Integrable (fun x=>‖g x‖) := g.integrable.norm
  have H : ∀ᵐ x : V ∂volume,‖‖g x‖‖≤SchwartzMap.seminorm ℝ 0 0 g :=
    ae_of_all _ (fun x=>by rw [norm_norm]; exact norm_le_seminorm ℝ g x)
  have E := hI.bdd_mul g.continuous.norm.aestronglyMeasurable H
  change Integrable (fun x=>‖g x‖^2) volume
  simpa only [pow_two] using E

theorem positive_integral_of_open_value (g : V→ℝ) (hg : Continuous g) (hI : Integrable g)
    (h₀ : ∀ x,0≤g x) (x : V) (hx : 0<g x) : 0<∫ v,g v := by
  apply (integral_pos_iff_support_of_nonneg h₀ hI).mpr
  have hS : IsOpen {y | 0<g y} := isOpen_lt continuous_const hg
  have HS : {y : V | 0<g y}⊆Function.support g := fun _ h=>ne_of_gt h
  exact (hS.measure_pos volume ⟨x,hx⟩).trans_le (measure_mono HS)

theorem normalized_density_properties (F : V→ℝ) (hF : Continuous F) (hI : Integrable F)
    (hPos : ∀ x,0≤F x) (hMass : 0<∫ x,F x)
    {R c : ℝ} (hc : 0<c) (hL : ∀ x∈closedBall (0:V) R,c≤F x)
    (hBand : ∀ v : V,1≤‖v‖ → (∫ x,phase v x*(F x:ℂ))=0) :
    ∃ μ : Measure V, IsProbabilityMeasure μ ∧
      (∀ v : V,1≤‖v‖ → (∫ x,phase v x ∂μ)=0) ∧
      ∃ c' > 0,∀ S⊆closedBall (0:V) R,MeasurableSet S → c'*volume.real S≤μ.real S := by
  let M : ℝ := ∫ x,F x
  have hM : 0<M := hMass
  let g (x : V) : ℝ≥0 := ⟨F x/M,div_nonneg (hPos x) hM.le⟩
  have hG (x : V) : (g x:ℝ)=F x/M := rfl
  have hm : Measurable g := by
    change Measurable (fun x=>(⟨F x/M,div_nonneg (hPos x) hM.le⟩:ℝ≥0))
    exact (hF.measurable.div_const _).subtype_mk
  let μ := volume.withDensity (fun x=>(g x:ℝ≥0∞))
  have hgi : Integrable (fun x=>(g x:ℝ)) := hI.div_const _
  have hgi1 : (∫ x,(g x:ℝ))=1 := by
    simp only [hG,integral_div]
    change M/M=1
    exact div_self hM.ne'
  have hμS (S : Set V) (hs : MeasurableSet S) :
      μ S=ENNReal.ofReal (∫ x in S,(g x:ℝ)) := by
    rw [show μ S=∫⁻ x in S,(g x:ℝ≥0∞) from withDensity_apply (fun x=>(g x:ℝ≥0∞)) hs]
    rw [ofReal_integral_eq_lintegral_ofReal hgi.integrableOn (ae_of_all _ (fun x=>(g x).2))]
    simp only [ENNReal.ofReal_coe_nnreal]
  refine ⟨μ,⟨by rw [hμS _ MeasurableSet.univ,setIntegral_univ,hgi1,ENNReal.ofReal_one]⟩,?_ ,?_⟩
  · intro v hv
    rw [show (∫ x,phase v x ∂μ) = ∫ x,g x • phase v x from
      integral_withDensity_eq_integral_smul hm _]
    have e (x : V) : g x • phase v x=(↑M:ℂ)⁻¹*(phase v x*(F x:ℂ)) := by
      change ((g x:ℝ):ℂ)*phase v x=_
      rw [hG,Complex.ofReal_div]
      ring
    simp_rw [e]
    have H : (∫ x,(↑M:ℂ)⁻¹*(phase v x*(F x:ℂ))) = (↑M:ℂ)⁻¹*(∫ x,phase v x*(F x:ℂ)) :=
      integral_const_mul _ _
    rw [H,hBand v hv,mul_zero]
  · refine ⟨c/M,div_pos hc hM,fun S hS hs=>?_⟩
    change c/M*(volume S).toReal≤(μ S).toReal
    have hNonneg : 0 ≤ ∫ x in S,(g x:ℝ) := integral_nonneg (fun x=>(g x).2)
    rw [hμS _ hs,ENNReal.toReal_ofReal hNonneg]
    have H := setIntegral_mono_on (f:=fun _=>(c/M)) (g:=fun x=>(g x:ℝ))
      (s:=S) (μ:=volume) ?_ hgi.integrableOn hs
      (fun x hx=>div_le_div_of_nonneg_right (hL x (hS hx)) hM.le)
    · simpa only [setIntegral_const,smul_eq_mul,mul_comm] using H
    · have hFin : volume S<∞ := (measure_mono hS).trans_lt (isCompact_closedBall (0:V) R).measure_lt_top
      letI : IsFiniteMeasure (volume.restrict S) := ⟨by simpa only [Measure.restrict_apply_univ] using hFin⟩
      exact integrable_const _

/-- The Fourier transform of a nonnegative bump of sufficiently
small radius stays uniformly bounded away from zero on the
specified physical ball. -/
theorem fourier_lower_on_ball (b : ContDiffBump (0:V)) (f : 𝓢(V,ℂ))
    (hf : ∀ x,f x=(b x:ℂ))
    {R : ℝ} (hScale : 2*π*b.rOut*R≤1)
    {x : V} (hx : x∈closedBall (0:V) R) :
    (∫ v,b v)/2≤(𝓕 f x).re := by
  have hn : ‖x‖≤R := mem_closedBall_zero_iff.mp hx
  let G (v : V) : ℂ := Complex.exp ((↑(-2*π*inner ℝ v x):ℂ)*Complex.I)*f v
  have hGm : Continuous G := by unfold G; fun_prop
  have hGi : Integrable G := f.integrable.mono hGm.aestronglyMeasurable (ae_of_all _ (fun v=>by
    unfold G
    rw [norm_mul,Complex.norm_exp]
    simp [Complex.mul_re]))
  have hBi : Integrable (fun v=>b v) := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have he : (𝓕 f x).re=∫ v,(G v).re := by
    rw [SchwartzMap.fourier_coe,Real.fourier_eq']
    exact (integral_re hGi).symm
  rw [he,←integral_div]
  apply integral_mono (hBi.div_const _) hGi.re
  intro v
  change b v/2≤(G v).re
  by_cases hv : b.rOut≤‖v‖
  · have hzero : b v=0 := b.zero_of_le_dist (by simpa only [dist_zero_right] using hv)
    simp only [G,hf,hzero,Complex.ofReal_zero,mul_zero,Complex.zero_re,zero_div,le_refl]
  · have hb : ‖v‖≤b.rOut := (lt_of_not_ge hv).le
    have hInn : |inner ℝ v x|≤b.rOut*R :=
      (abs_real_inner_le_norm v x).trans (mul_le_mul hb hn (norm_nonneg _) b.rOut_pos.le)
    have hArg : |-2*π*inner ℝ v x|≤1 := by
      rw [abs_mul,abs_of_nonpos (show -2*π≤0 by nlinarith only [pi_pos])]
      have H := mul_le_mul_of_nonneg_left hInn (show 0≤ -(-2*π) by nlinarith only [pi_pos])
      linarith only [H,hScale]
    have hCos : (1/2:ℝ)≤Real.cos (-2*π*inner ℝ v x) := by
      have H := one_sub_sq_div_two_le_cos (x:=-2*π*inner ℝ v x)
      have H' : (-2*π*inner ℝ v x)^2≤1 := by
        rw [←sq_abs (-2*π*inner ℝ v x)]
        simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hArg 2
      linarith only [H,H']
    have e : (G v).re=Real.cos (-2*π*inner ℝ v x)*b v := by
      simp [G,hf,Complex.mul_re,Complex.mul_im,Complex.exp_re]
    rw [e]
    have H := mul_le_mul_of_nonneg_right hCos (b.nonneg' v)
    linarith only [H]

theorem exists_lowPass_probability (R : ℝ) (hR : 0≤R) :
    ∃ μ : Measure V, IsProbabilityMeasure μ ∧
      (∀ v : V,1≤‖v‖ → (∫ x,phase v x ∂μ)=0) ∧
      ∃ c > 0,∀ S⊆closedBall (0:V) R,MeasurableSet S → c*volume.real S≤μ.real S := by
  let q : ℝ := 2*π*(R+1)
  have hq : 0<q := by
    dsimp only [q]
    exact mul_pos (mul_pos (by norm_num) pi_pos) (by linarith only [hR])
  let δ : ℝ := min (1/4:ℝ) (1/q)
  have hδ : 0<δ := lt_min (by norm_num) (div_pos zero_lt_one hq)
  have hδ' : δ≤1/4 := min_le_left _ _
  have hδq : δ*q≤1 := (le_div_iff₀ hq).mp (min_le_right _ _)
  let b : ContDiffBump (0:V) := ⟨δ/2,δ,by linarith only [hδ],by linarith only [hδ]⟩
  have hfSupp : HasCompactSupport (fun x:V=>(b x:ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hfSm : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x:V=>(b x:ℂ)) := Complex.ofRealCLM.contDiff.comp b.contDiff
  let f := hfSupp.toSchwartzMap hfSm
  have hf (x : V) : f x=(b x:ℂ) := rfl
  have hBI : Integrable (fun x=>b x) := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hCenter : b 0=1 := b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  have hM : 0<∫ x,b x := positive_integral_of_open_value b b.continuous hBI (b.nonneg') 0
    (by rw [hCenter]; exact zero_lt_one)
  have hScale : 2*π*b.rOut*R≤1 := by
    have H : 0≤2*π*δ := mul_nonneg (mul_nonneg (by norm_num) pi_pos.le) hδ.le
    change 2*π*δ*R≤1
    dsimp only [q] at hδq
    nlinarith only [H,hδq]
  have hF (x : V) (hx : x∈closedBall (0:V) R) :
      ((∫ x,b x)/2)^2≤densityCore f x := by
    have H := (fourier_lower_on_ball b f hf hScale hx).trans (Complex.re_le_norm _)
    exact pow_le_pow_left₀ (by linarith only [hM]) H _
  have hI := densityCore_integrable f
  have hFC : Continuous (densityCore f) := (SchwartzMap.continuous _).norm.pow _
  have hNormal : 0<∫ x,densityCore f x :=
    positive_integral_of_open_value _ hFC hI (fun _=>sq_nonneg _) 0
      ((pow_pos (by linarith only [hM] : 0<(∫ x,b x)/2) 2).trans_le
        (hF 0 (mem_closedBall_self hR)))
  apply normalized_density_properties _ hFC hI (fun _=>sq_nonneg _) hNormal
    (pow_pos (by linarith only [hM] : 0<(∫ x,b x)/2) 2) hF
  intro v hv
  apply density_character_vanishes f (δ:=δ)
  · intro x
    rw [hf,Complex.conj_ofReal]
  · intro x
    rw [hf,hf,b.neg]
  · intro x hx
    rw [hf,b.zero_of_le_dist (by simpa only [dist_zero_right] using hx),Complex.ofReal_zero]
  · linarith only [hδ']
  · exact hv

#print axioms densityCore_integrable
#print axioms normalized_density_properties
#print axioms exists_lowPass_probability

end PeakFlat.LowPassProbability
