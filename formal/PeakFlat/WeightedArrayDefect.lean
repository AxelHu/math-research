import PeakFlat.ScaledCutoffDerivatives
import PeakFlat.ProductDerivativeLoss
import PeakFlat.BoundedCharacteristicDerivatives
import Mathlib.Tactic

/-! A polynomially weighted spatial defect for the true array law, assuming
the prescribed number of small characteristic factors throughout the actual
transition annulus. The polynomial factor comes only from finitely many
derivatives and the size of their frequency window. -/
noncomputable section
namespace PeakFlat.WeightedArrayDefect
open MeasureTheory Measure Metric Set Module Finset
open LowPassSchwartz ActualFourierLaw ActualArray SignedFourierTransport
  FourierWeightedWindow ProductDerivativeLoss BoundedCharacteristicDerivatives ScaledCutoffDerivatives
open scoped RealInnerProductSpace SchwartzMap FourierTransform ENNReal

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

universe u

theorem actual_array_window_defect_uniform
    (χ : 𝓢(W,ℂ))
    (hInner : ∀ u,‖u‖≤1 → χ u=1) (hOuter : ∀ u,2≤‖u‖ → χ u=0) (b : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0≤C ∧
      ∀ {I : Type u} [Fintype I] (ν : Measure V) [IsProbabilityMeasure ν] (L : I→V→L[ℝ] W)
        (A D t ρ R : ℝ) (m : ℕ),
      0≤A → (∀ᵐ x ∂ν,‖x‖≤A) → 0≤D → (∀ i,‖L i‖≤D) →
      0<t → t≤1 → 0<ρ → ρ≤1 → 1≤R →
      (∀ ξ, R≤‖ξ‖ → ‖ξ‖≤2*R/ρ →
        ∃ G : Finset I, m≤G.card ∧ ∀ i∈G,‖fourier ν ((L i).adjoint ξ)‖≤t) →
      ∀ y,(1+‖y‖)^b*
        ‖band (fun ξ=>dilatedCutoff χ R (ρ • ξ)) (arrayLaw ν L) y-
          band (dilatedCutoff χ R) (arrayLaw ν L) y‖ ≤
        C*(2*R/ρ)^n*(1+2*Real.pi*(D*A)/t*Fintype.card I)^n*t^m := by
  obtain ⟨n,C,hC,hWin⟩ := weighted_compact_window_bound (V:=W) b
  obtain ⟨E,hE,hCut⟩ := cutoffDifference_derivatives_uniform χ n
  refine ⟨n,C*(2^n*E),by positivity,?_⟩
  intro I _ ν _ L A D t ρ R m hA hν hD hL ht ht₁ hρ hρ₁ hR hGood y
  classical
  let μ := arrayLaw ν L
  let F (ξ : W) := cutoffDifference χ R ρ ξ*fourier μ ξ
  let B := 2*R/ρ
  let K := 2*Real.pi*(D*A)
  let P : ℝ := 1+K/t*Fintype.card I
  have hR₀ : 0<R := by linarith only [hR]
  have hB₁ : 1≤B := (le_div_iff₀ hρ).mpr (by linarith only [hρ₁,hR])
  have hK : 0≤K := by positivity
  have hP₁ : 1≤P := le_add_of_nonneg_right (by positivity)
  have h₁ (u : W) (hu : ‖u‖≤R) : dilatedCutoff χ R u=1 := by
    apply hInner
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le),←div_eq_inv_mul]
    exact (div_le_one₀ hR₀).mpr hu
  have h₂ (u : W) (hu : 2*R≤‖u‖) : dilatedCutoff χ R u=0 := by
    apply hOuter
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le),←div_eq_inv_mul]
    exact (le_div_iff₀ hR₀).mpr hu
  have hSupp : tsupport F⊆{ξ : W | R≤‖ξ‖}∩closedBall (0:W) B :=
    window_defect_support (dilatedCutoff χ R) (fourier μ) hρ hρ₁ h₁ h₂
  have hSmooth := fourier_smooth_of_bounded ν hν
  have hFactor (i : I) :
      ContDiff ℝ (↑(⊤:ENat) : WithTop ENat) (fun ξ=>fourier ν ((L i).adjoint ξ)) :=
    hSmooth.comp (L i).adjoint.contDiff
  have hProd : ∀ ξ, fourier μ ξ=∏ i,fourier ν ((L i).adjoint ξ) := arrayLaw_fourier ν L
  have hμ : ContDiff ℝ (↑(⊤:ENat) : WithTop ENat) (fourier μ) := by
    simp_rw [funext hProd]
    exact contDiff_prod (fun i _=>hFactor i)
  have hF : ContDiff ℝ (↑(⊤:ENat) : WithTop ENat) F :=
    (cutoffDifference_smooth χ R ρ).mul hμ
  have hCompact : HasCompactSupport F :=
    (isCompact_closedBall (0:W) B).of_isClosed_subset isClosed_closure
      (hSupp.trans inter_subset_right)
  let f := hCompact.toSchwartzMap hF
  have hFD (j : ℕ) (hj : j≤n) (x : W) (hx : x∈closedBall (0:W) B) :
      ‖iteratedFDeriv ℝ j (f:W→ℂ) x‖≤(2:ℝ)^n*E*P^n*t^m := by
    change ‖iteratedFDeriv ℝ j F x‖≤_
    by_cases hxR : R≤‖x‖
    · obtain ⟨good,hgm,hg⟩ := hGood x hxR (mem_closedBall_zero_iff.mp hx)
      have hPowers (k : ℕ) (hk : k≤n) :
          ‖iteratedFDeriv ℝ k (fourier μ) x‖≤t^m*P^n := by
        have hw := iterated_deriv_product_loss_on_good
          (univ : Finset I) good (subset_univ _) (fun i ξ=>fourier ν ((L i).adjoint ξ))
          hK ht ht₁ (fun i _=>hFactor i) x k (fun i _=>fourier_norm_le_one _ _) hg
          (fun i _ ℓ _ _=> (array_factor_derivative_bound ν hA hν (L i) ℓ x).trans
            (pow_le_pow_left₀ (by positivity) (by dsimp [K]; gcongr; exact hL i) _))
        rw [←funext hProd,Finset.card_univ] at hw
        refine hw.trans (mul_le_mul (pow_le_pow_of_le_one ht.le ht₁ hgm) ?_
          (by positivity) (by positivity))
        exact (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by norm_num)) _).trans
          (pow_le_pow_right₀ hP₁ hk)
      have hj' : (j:WithTop ENat)≤(↑(⊤:ENat) : WithTop ENat) :=
        WithTop.coe_le_coe.mpr (le_top (a:=(j:ENat)))
      refine (norm_iteratedFDeriv_mul_le (cutoffDifference_smooth χ R ρ) hμ x hj').trans ?_
      calc
        _ ≤ ∑ ℓ∈Finset.range (j+1),(j.choose ℓ:ℝ)*E*(t^m*P^n) := by
          apply Finset.sum_le_sum
          intro ℓ hℓ
          have hl := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)).trans hj
          have hc := hCut R ρ hR hρ.le hρ₁ ℓ hl x
          have hnB : 0≤‖iteratedFDeriv ℝ (j-ℓ) (fourier μ) x‖ := norm_nonneg _
          exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity))
            (hPowers _ ((Nat.sub_le _ _).trans hj)) hnB (by positivity)
        _ = (2:ℝ)^j*E*(t^m*P^n) := by
          rw [←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]
          norm_num
        _ ≤ _ := by
          have H := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj
          calc
            _ ≤ (2:ℝ)^n*E*(t^m*P^n) := by gcongr
            _ = _ := by ring
    · have hz : iteratedFDeriv ℝ j F x=0 := by
        by_contra hn
        exact hxR (hSupp (support_iteratedFDeriv_subset j (Function.mem_support.mpr hn))).1
      rw [hz,norm_zero]
      positivity
  have hχI : Integrable (dilatedCutoff χ R) :=
    χ.integrable.comp_smul (inv_ne_zero hR₀.ne')
  rw [band_defect_eq_schwartz_fourier _ hχI μ hρ.ne' f (fun ξ=>rfl)]
  exact (hWin f B _ hB₁ (by positivity) (hSupp.trans inter_subset_right) hFD y).trans_eq
    (by dsimp [P,K,B]; ring)

theorem actual_array_window_defect {I : Type*} [Fintype I]
    (χ : 𝓢(W,ℂ))
    (hInner : ∀ u,‖u‖≤1 → χ u=1) (hOuter : ∀ u,2≤‖u‖ → χ u=0) (b : ℕ) :
    ∃ (n : ℕ) (C : ℝ), 0≤C ∧
      ∀ (ν : Measure V) [IsProbabilityMeasure ν] (L : I→V→L[ℝ] W)
        (A D t ρ R : ℝ) (m : ℕ),
      0≤A → (∀ᵐ x ∂ν,‖x‖≤A) → 0≤D → (∀ i,‖L i‖≤D) →
      0<t → t≤1 → 0<ρ → ρ≤1 → 1≤R →
      (∀ ξ, R≤‖ξ‖ → ‖ξ‖≤2*R/ρ →
        ∃ G : Finset I, m≤G.card ∧ ∀ i∈G,‖fourier ν ((L i).adjoint ξ)‖≤t) →
      ∀ y,(1+‖y‖)^b*
        ‖band (fun ξ=>dilatedCutoff χ R (ρ • ξ)) (arrayLaw ν L) y-
          band (dilatedCutoff χ R) (arrayLaw ν L) y‖ ≤
        C*(2*R/ρ)^n*(1+2*Real.pi*(D*A)/t*Fintype.card I)^n*t^m := by
  obtain ⟨n,C,hC,H⟩ := actual_array_window_defect_uniform (V:=V) χ hInner hOuter b
  exact ⟨n,C,hC,H (I:=I)⟩

#print axioms actual_array_window_defect_uniform
#print axioms actual_array_window_defect
end PeakFlat.WeightedArrayDefect
