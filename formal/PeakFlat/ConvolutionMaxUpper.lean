import PeakFlat.ConcreteArraySmallBallCap
import PeakFlat.ArrayCutoffExistence
import PeakFlat.IdentityArrayLaw
import Mathlib.Tactic

/-! The maximum-ball upper bound for the genuine unnormalized
convolution powers, with exponent loss C*t^m. -/
noncomputable section
namespace PeakFlat.ConvolutionMaxUpper
open MeasureTheory Measure Filter Metric Module Set Topology
open ActualArray ActualFourierLaw ActualMeshRate FourierCollision CenteredTaylor AffineWindowLaw
open ConvolutionEntropy ConcreteArraySmallBallCap ScaledSimilarityClosure
open NormalizedSimilarityFamily IdentityArrayLaw ArrayCutoffExistence ActualArrayRecursion
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [Nontrivial V]
  [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 850000 in
theorem convolution_max_ball_upper {J : ℕ}
    (ν : Measure V) [IsProbabilityMeasure ν]
    (p : Fin J→ℝ≥0∞) (A : Fin J→V→L[ℝ] V) (w : Fin J→V) (r : Fin J→ℝ)
    (hA : ∀ j,adjointRatio (A j) (r j))
    (hp : ∀ j,p j≠⊤) (hν : ν=∑ j,p j • ν.map (fun x=>A j x+w j))
    {a β : ℝ} (ha : 0<a) (ha₁ : a≤1) (hβ : 0≤β) (hβ₁ : β<1)
    (hLo : ∀ j,a≤r j) (hHi : ∀ j,r j≤β)
    {Q : ℝ≥0} (hQ : 0<Q) {Qd : ℝ} (hQd : 0≤Qd)
    (hSupp : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ)) (hdν : ∀ᵐ x ∂differenceLaw ν,‖x‖≤Qd)
    (hCenter : ∀ v : V,(∫ x,inner ℝ v x ∂ν)=0)
    (hSpan : Submodule.span ℝ ν.support=⊤)
    (hDiff : Submodule.span ℝ ((fun z : V×V=>z.1-z.2) '' (ν.support×ˢν.support))=⊤)
    (hStrict : ∀ z : V,z≠0 → ‖fourier ν z‖<1)
    {t : ℝ} (ht : 0<t) (hpeak : peakHeight ν<t) (ht₁ : t<1) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,∀ y : V,∀ s∈Ioc (0:ℝ) 1,
      (convolutionPower ν (n+1)).real (closedBall y s)≤C*s^((finrank ℝ V:ℝ)-C*t^(n+1)) := by
  obtain ⟨χ,hχ,hχ₁,hχ₀⟩ := exists_array_cutoff (W:=V)
  let B : Unit→V→L[ℝ] V := fun _=>ContinuousLinearMap.id ℝ V
  have hB : ∀ y≠0,∃ G : Finset Unit,1≤G.card ∧ ∀ i∈G,(B i).adjoint y≠0 := by
    intro y hy
    exact ⟨{()},by simp,fun i _=>by simpa only [B,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply] using hy⟩
  obtain ⟨C,hC,H⟩ := concrete_array_small_ball_cap (W:=V) ν p A w r hA hp hν ha hβ hβ₁ hLo hHi
    hQ hQd hSupp hdν hCenter hSpan hDiff hStrict χ hχ hχ₁ hχ₀ B Nat.one_pos hB ht hpeak ht₁
  have hN : Tendsto (fun n : ℕ=>n+1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ=>Nat.le_succ n) tendsto_id
  have hE := ((tendsto_pow_atTop_nhds_zero_of_lt_one ht.le ht₁).comp hN).const_mul C
  rw [mul_zero] at hE
  have hd : 0<(finrank ℝ V:ℝ) := Nat.cast_pos.mpr finrank_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [H,hE.eventually_lt_const hd] with n hn he y s hs
  let m := n+1
  let c := (Real.sqrt (m:ℝ))⁻¹
  have hm : 1≤(m:ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hc : 0<c := inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le hm))
  have hc₁ : c≤1 := inv_le_one_of_one_le₀ (by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hm)
  have hcs : c*s∈Ioc (0:ℝ) 1 :=
    ⟨mul_pos hc hs.1,(mul_le_of_le_one_left hs.1.le hc₁).trans hs.2⟩
  have H' := hn (identityFamily ha₁ m) (c • y) (c*s) hcs
  simp only [one_mul] at H'
  rw [show arrayLaw ν (array B (identityFamily ha₁ m))=
    scaleTranslate (convolutionPower ν m) c 0 from identity_array_is_scaled_convolution ν ha₁ m] at H'
  simp only [Measure.real,scaleTranslate_apply_closedBall _ hc,sub_zero,smul_smul,
    inv_mul_cancel₀ hc.ne',one_smul,mul_div_cancel_left₀ _ hc.ne'] at H'
  have hα : 0≤(finrank ℝ V:ℝ)-C*t^(n+1) := sub_nonneg.mpr he.le
  exact H'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mul_nonneg hc.le hs.1.le) (mul_le_of_le_one_left hs.1.le hc₁) hα) hC.le)

#print axioms convolution_max_ball_upper
end PeakFlat.ConvolutionMaxUpper
