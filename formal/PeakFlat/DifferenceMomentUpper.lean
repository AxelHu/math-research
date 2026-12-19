import PeakFlat.ConcreteArraySmallBallCap
import PeakFlat.ArrayCutoffExistence
import PeakFlat.DifferenceArrayLaw
import PeakFlat.ActualMoment
import Mathlib.Tactic

/-! The all-scale small-ball bound and even Fourier moment estimate
for actual differences of independent convolution sums. -/
noncomputable section
namespace PeakFlat.DifferenceMomentUpper
open MeasureTheory Measure Filter Metric Module Set Topology
open ActualArray ActualFourierLaw ActualMeshRate FourierCollision CenteredTaylor AffineWindowLaw
open ActualMoment ConvolutionEntropy ConcreteArraySmallBallCap ScaledSimilarityClosure
open NormalizedSimilarityFamily DifferenceArrayLaw ArrayCutoffExistence ActualArrayRecursion
open scoped ENNReal NNReal RealInnerProductSpace SchwartzMap

variable {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [Nontrivial V]
  [MeasurableSpace V] [BorelSpace V]

set_option maxHeartbeats 850000 in
theorem difference_max_ball_upper {J : ℕ}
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
      (differenceLaw (convolutionPower ν (n+1))).real (closedBall y s)≤C*s^((finrank ℝ V:ℝ)-C*t^(2*(n+1))) := by
  obtain ⟨χ,hχ,hχ₁,hχ₀⟩ := exists_array_cutoff (W:=V)
  obtain ⟨C,hC,H⟩ := concrete_array_small_ball_cap (W:=V) ν p A w r hA hp hν ha hβ hβ₁ hLo hHi
    hQ hQd hSupp hdν hCenter hSpan hDiff hStrict χ hχ hχ₁ hχ₀ differenceBlock
    (by norm_num : 0<(2:ℕ)) difference_adjoint_norm_has_two ht hpeak ht₁
  have hN : Tendsto (fun n : ℕ=>n+1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ=>Nat.le_succ n) tendsto_id
  have hE : Tendsto (fun n : ℕ=>C*t^(2*(n+1))) atTop (𝓝 (C*0)) := by
    simpa only [pow_mul,Function.comp_apply] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg t)
        (pow_lt_one₀ ht.le ht₁ (by norm_num : (2:ℕ)≠0))).comp hN).const_mul C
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
  have H' := hn (differenceFamily ha₁ m) (c • y) (c*s) hcs
  rw [show arrayLaw ν (array differenceBlock (differenceFamily ha₁ m))=
    scaleTranslate (differenceLaw (convolutionPower ν m)) c 0 from difference_array_is_scaled_difference ν ha₁ m] at H'
  simp only [Measure.real,scaleTranslate_apply_closedBall _ hc,sub_zero,smul_smul,
    inv_mul_cancel₀ hc.ne',one_smul,mul_div_cancel_left₀ _ hc.ne'] at H'
  have hα : 0≤(finrank ℝ V:ℝ)-C*t^(2*(n+1)) := sub_nonneg.mpr he.le
  exact H'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (mul_nonneg hc.le hs.1.le) (mul_le_of_le_one_left hs.1.le hc₁) hα) hC.le)

omit [CompleteSpace V] [Nontrivial V] in
/-- Convert a uniform difference-ball estimate at the sharp clock into
a genuine even Fourier moment estimate, with a common prefactor in m. -/
theorem uniform_fourier_moment_from_difference
    (ν : Measure V) [IsProbabilityMeasure ν] {C t : ℝ} (hC : 0<C)
    (hSmall : ∀ᶠ n : ℕ in atTop,∀ s∈Ioc (0:ℝ) 1,
      (differenceLaw (convolutionPower ν (n+1))).real (closedBall (0:V) s)≤
        C*s^((finrank ℝ V:ℝ)-C*t^(2*(n+1)))) :
    ∃ D>0,∀ᶠ n : ℕ in atTop,∀ T≥1,
      (∫ ξ in closedBall (0:V) T,‖fourier ν ξ‖^(2*(n+1)))≤D*T^(C*t^(2*(n+1))) := by
  obtain ⟨E,hE,H⟩ := fourier_even_moment_collision_bound (V:=V)
  refine ⟨E*C,mul_pos hE hC,?_⟩
  filter_upwards [hSmall] with n hn T hT
  have hT' : 0<T := zero_lt_one.trans_le hT
  have hc := hn T⁻¹ ⟨inv_pos.mpr hT',inv_le_one_of_one_le₀ hT⟩
  refine (H ν (n+1) hT').trans (((mul_le_mul_of_nonneg_left hc
    (mul_nonneg hE.le (pow_nonneg hT'.le _)))).trans_eq ?_)
  rw [Real.inv_rpow hT'.le,←Real.rpow_natCast,←Real.rpow_neg hT'.le]
  calc
    _ = E*C*(T^(finrank ℝ V:ℝ)*T^(-(↑(finrank ℝ V)-C*t^(2*(n+1))))) := by ring
    _ = _ := by rw [←Real.rpow_add hT',show (finrank ℝ V:ℝ)+(-((finrank ℝ V:ℝ)-C*t^(2*(n+1))))=
        C*t^(2*(n+1)) by ring]

#print axioms difference_max_ball_upper
#print axioms uniform_fourier_moment_from_difference
end PeakFlat.DifferenceMomentUpper
