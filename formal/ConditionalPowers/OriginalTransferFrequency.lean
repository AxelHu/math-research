import ConditionalPowers.ScaledBand
import ConditionalPowers.ParameterChartCutoff
import ConditionalPowers.ComplexTransferBand
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Metric
open scoped FourierTransform
namespace ConditionalPowers.OriginalTransferFrequency
open LocalizedTail ComplexTransferBand
variable {V ι:Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
/-- Choose the low-pass and the actual dyadic difference together. Its
spectrum is smooth, compact, and identically zero near zero, so 4.2
can be applied directly to the increment, without an extra multiplier. -/
theorem choose (B:OrthonormalBasis ι ℝ V):
    ∃ φ g:SchwartzMap V ℂ,(𝓕 φ) 0=1 ∧ HasCompactSupport (g:V→ℂ) ∧
      (∀ z,‖z‖<1/4 ∨ 1<‖z‖ → g z=0) ∧
      ∀ a:ℝ,∀ z:V,diff φ a z=dilated (𝓕⁻ (g:V→ℂ)) a z := by
  obtain ⟨χ,hχ,hs,_,hone⟩:=ParameterChartCutoff.cutoff B
  let φ:SchwartzMap V ℂ:=𝓕⁻ χ
  have hbas:(φ:V→ℂ)=𝓕⁻ (χ:V→ℂ):=SchwartzMap.fourierInv_coe χ
  let f:=fun z:V=>χ ((2:ℝ)⁻¹ • z)
  have hc:HasCompactSupport f:=hχ.comp_smul (by norm_num : (2:ℝ)⁻¹≠0)
  let χ₂:=hc.toSchwartzMap (χ.smooth'.comp (by change ContDiff ℝ _ (fun z:V=>(2:ℝ)⁻¹ • z);fun_prop))
  let g:SchwartzMap V ℂ:=χ₂-χ
  have eg (z:V):g z=χ ((2:ℝ)⁻¹ • z)-χ z:=rfl
  have hz (z:V) (h:1/3<‖z‖):χ z=0:=by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have H:=hs hx
    exact (not_le.mpr h) (by simpa only [mem_closedBall,dist_zero_right] using H)
  refine ⟨φ,g,?_,hc.sub hχ,?_,?_⟩
  · simpa [φ] using hone 0 (by norm_num)
  · intro z ht
    rw [eg];have e:‖(2:ℝ)⁻¹ • z‖=2⁻¹*‖z‖:=norm_smul_of_nonneg (by norm_num : (0:ℝ)≤2⁻¹) z
    rcases ht with h|h
    · rw [hone _ (by rw [e];linarith),hone _ h.le,sub_self]
    · rw [hz _ (by rw [e];linarith),hz _ (by linarith),sub_self]
  · have hsub (x:V):𝓕⁻ (g:V→ℂ) x=dilated (φ:V→ℂ) 2 x-φ x:=by
      rw [←SchwartzMap.fourierInv_coe]
      change (𝓕⁻ (χ₂-χ):SchwartzMap V ℂ) x=_
      change (FourierTransform.fourierInvCLM ℂ (SchwartzMap V ℂ) (χ₂-χ)) x=_
      rw [map_sub]
      change (𝓕⁻ χ₂:SchwartzMap V ℂ) x-φ x=_
      have hscale:=ScaledBand.inverse_rescale χ (by norm_num:0<(2:ℝ)) x
      rw [←hbas] at hscale
      have e₂:(𝓕⁻ χ₂:SchwartzMap V ℂ) x=𝓕⁻ (fun ξ=>χ ((2:ℝ)⁻¹ • ξ)) x:=congrFun (SchwartzMap.fourierInv_coe χ₂) x
      exact congrArg (fun v:ℂ=>v-φ x) (e₂.trans hscale)
    intro a z
    unfold diff dilated
    rw [hsub]
    simp only [dilated,smul_smul,mul_pow,Complex.ofReal_mul];ring
#print axioms choose
end ConditionalPowers.OriginalTransferFrequency
