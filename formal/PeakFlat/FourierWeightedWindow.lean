import PeakFlat.SignedFourierTransport
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic

/-! Compact-frequency defect derivatives control spatial decay with one
fixed finite collection of derivative orders. This is the integration by
parts step expressed by the verified Schwartz Fourier estimates. -/
noncomputable section
namespace PeakFlat.FourierWeightedWindow
open MeasureTheory Measure Metric Set Module Finset
open LowPassSchwartz ActualFourierLaw SignedFourierTransport
open scoped RealInnerProductSpace FourierTransform SchwartzMap NNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem band_defect_eq_schwartz_fourier
    (χ : V→ℂ) (hχ : Integrable χ) (ν : Measure V) [IsProbabilityMeasure ν]
    {ρ : ℝ} (hρ : ρ≠0) (F : 𝓢(V,ℂ))
    (hF : ∀ ξ,F ξ=(χ (ρ • ξ)-χ ξ)*fourier ν ξ) (y : V) :
    band (fun ξ=>χ (ρ • ξ)) ν y-band χ ν y=(𝓕 F) y := by
  unfold band
  rw [←integral_sub (band_integrand _ (hχ.comp_smul hρ) ν y) (band_integrand _ hχ ν y)]
  change (∫ ξ,_) = ((𝓕 F : 𝓢(V,ℂ)) : V→ℂ) y
  rw [SchwartzMap.fourier_coe,Real.fourier_eq']
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  change χ (ρ • ξ)*fourier ν ξ*phase ξ (-y)-χ ξ*fourier ν ξ*phase ξ (-y)=
    Complex.exp ((↑(-2*Real.pi*inner ℝ ξ y):ℂ)*Complex.I)*F ξ
  rw [hF]
  simp only [phase,inner_neg_left]
  rw [real_inner_comm y ξ,show -2*Real.pi*inner ℝ y ξ=2*Real.pi*(-inner ℝ y ξ) by ring]
  ring

/-- The Fourier transform is bounded from a finite family of Schwartz
seminorms to the pointwise norm with any fixed polynomial decay weight. -/
theorem fourier_weighted_seminorm_bound (b : ℕ) :
    ∃ (S : Finset (ℕ×ℕ)) (C : ℝ≥0), C≠0 ∧ ∀ (F : 𝓢(V,ℂ)) (y : V),
      (1+‖y‖)^b*‖(𝓕 F) y‖≤(2:ℝ)^b*C*(S.sup (schwartzSeminormFamily ℂ V ℂ)) F := by
  let L : 𝓢(V,ℂ)→L[ℂ] 𝓢(V,ℂ) := FourierTransform.fourierCLM ℂ 𝓢(V,ℂ)
  let Q := schwartz_withSeminorms ℂ V ℂ
  let out : Seminorm ℂ 𝓢(V,ℂ) := SchwartzMap.seminorm ℂ 0 0+SchwartzMap.seminorm ℂ b 0
  let p := out.comp L.toLinearMap
  have hc : Continuous out :=
    (Q.continuous_seminorm (0,0)).add (Q.continuous_seminorm (b,0))
  have hp : Continuous p := hc.comp L.continuous
  obtain ⟨S,C,hC,hBd⟩ := Seminorm.bound_of_continuous Q p hp
  refine ⟨S,C,hC,fun F y=>?_⟩
  let g := 𝓕 F
  have h₀ := SchwartzMap.norm_le_seminorm ℂ g y
  have hb := SchwartzMap.norm_pow_mul_le_seminorm ℂ g b y
  have hq : (1+‖y‖)^b*‖g y‖≤(2:ℝ)^b*out g := by
    by_cases h : ‖y‖≤1
    · have hpow : (1+‖y‖)^b ≤ 2^b := by
        exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) _
      exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (h₀.trans
          (le_add_of_nonneg_right (apply_nonneg (SchwartzMap.seminorm ℂ b 0) _))) (by positivity))
    · have hpow : (1+‖y‖)^b≤(2*‖y‖)^b :=
        pow_le_pow_left₀ (by positivity) (by linarith only [not_le.mp h]) _
      refine (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans ?_
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb.trans
        (le_add_of_nonneg_left (apply_nonneg (SchwartzMap.seminorm ℂ 0 0) _))) (by positivity)
  have h := Seminorm.le_def.mp hBd F
  have h' : out g≤C*(S.sup (schwartzSeminormFamily ℂ V ℂ)) F := h
  exact hq.trans ((mul_le_mul_of_nonneg_left h' (by positivity)).trans_eq (mul_assoc _ _ _).symm)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem compact_support_seminorm_bound (F : 𝓢(V,ℂ)) {R D : ℝ}
    (hR : 1≤R) (hD : 0≤D) (hSupp : tsupport (F:V→ℂ) ⊆ closedBall (0:V) R)
    (k n : ℕ) (hDer : ∀ ξ∈closedBall (0:V) R,‖iteratedFDeriv ℝ n (F:V→ℂ) ξ‖≤D) :
    SchwartzMap.seminorm ℂ k n F≤R^k*D := by
  refine SchwartzMap.seminorm_le_bound ℂ k n F (by positivity) fun x=>?_
  by_cases hx : x∈closedBall (0:V) R
  · exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.mp hx) _)
      (hDer x hx) (norm_nonneg _) (by positivity)
  · have hz : iteratedFDeriv ℝ n (F:V→ℂ) x=0 := by
      by_contra hn
      exact hx (hSupp (support_iteratedFDeriv_subset n (Function.mem_support.mpr hn)))
    rw [hz,norm_zero,mul_zero]
    positivity


/-- Uniform Schwartz estimate specialized to a Fourier window carried by a
ball of radius R. The constant and derivative order do not depend on R,
the law, or the number of factors. -/
theorem weighted_compact_window_bound (b : ℕ) :
    ∃ (n : ℕ) (C : ℝ),0<C ∧ ∀ (F : 𝓢(V,ℂ)) (R D : ℝ), 1≤R → 0≤D →
      tsupport (F:V→ℂ) ⊆ closedBall (0:V) R →
      (∀ j≤n,∀ ξ∈closedBall (0:V) R,‖iteratedFDeriv ℝ j (F:V→ℂ) ξ‖≤D) →
      ∀ y,(1+‖y‖)^b*‖(𝓕 F) y‖≤C*R^n*D := by
  obtain ⟨S,C,hC,hFourier⟩ := fourier_weighted_seminorm_bound (V:=V) b
  let n := S.sup (fun p=>max p.1 p.2)
  refine ⟨n,2^b*C,by exact mul_pos (by positivity) (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hC)),
    fun F R D hR hD hSupp hDer y=>?_⟩
  have hBound : (S.sup (schwartzSeminormFamily ℂ V ℂ)) F≤R^n*D := by
    refine Seminorm.finset_sup_apply_le (by positivity) fun p hp=>?_
    have H : max p.1 p.2≤n := Finset.le_sup (f:=fun q : ℕ×ℕ=>max q.1 q.2) hp
    change SchwartzMap.seminorm ℂ p.1 p.2 F≤R^n*D
    exact (compact_support_seminorm_bound F hR hD hSupp p.1 p.2
      (hDer p.2 ((le_max_right _ _).trans H))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR ((le_max_left _ _).trans H)) hD)
  exact (hFourier F y).trans ((mul_le_mul_of_nonneg_left hBound (by positivity)).trans_eq
    (mul_assoc _ _ _).symm)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The difference of two truncated inverse transforms lives in the true
transition annulus, not in the low-frequency central band. -/
theorem window_defect_support (χ f : V→ℂ) {r ρ : ℝ} (hρ : 0<ρ)
    (hρ₁ : ρ≤1) (hInner : ∀ u,‖u‖≤r → χ u=1) (hOuter : ∀ u,2*r≤‖u‖ → χ u=0) :
    tsupport (fun ξ=>(χ (ρ • ξ)-χ ξ)*f ξ) ⊆
      {ξ : V | r≤‖ξ‖} ∩ closedBall (0:V) (2*r/ρ) := by
  apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter isClosed_closedBall)
  intro ξ h
  have hn : (χ (ρ • ξ)-χ ξ)*f ξ≠0 := Function.mem_support.mp h
  have hs : ‖ρ • ξ‖=ρ*‖ξ‖ := by rw [norm_smul,Real.norm_of_nonneg hρ.le]
  refine ⟨?_ ,mem_closedBall_zero_iff.mpr ?_⟩
  · change r≤‖ξ‖
    by_contra! hh
    have hk : ‖ρ • ξ‖≤r := by
      rw [hs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hρ₁).trans hh.le
    exact hn (by rw [hInner _ hk,hInner _ hh.le,sub_self,zero_mul])
  · by_contra! hh
    have hk : 2*r≤‖ρ • ξ‖ := by rw [hs]; linarith [(div_lt_iff₀ hρ).mp hh]
    have hξ : 2*r≤‖ξ‖ := hk.trans (by rw [hs]; exact mul_le_of_le_one_left (norm_nonneg _) hρ₁)
    exact hn (by rw [hOuter _ hk,hOuter _ hξ,sub_self,zero_mul])

#print axioms band_defect_eq_schwartz_fourier
#print axioms fourier_weighted_seminorm_bound
#print axioms compact_support_seminorm_bound
end PeakFlat.FourierWeightedWindow
