import PeakFlat.BoundedCharacteristicDerivatives
import PeakFlat.ScaledCutoffDerivatives
import PeakFlat.L1BandComparison
import Mathlib.Tactic

/-! Uniform weighted pointwise decay of the genuine signed band for a
fixed normalized array size. This supplies finiteness of the initial
negative-part barrier ratio, not merely integrability. -/
noncomputable section
namespace PeakFlat.ActualWindowBound
open MeasureTheory Measure Set Metric Finset
open ActualArray ActualFourierLaw LowPassSchwartz SignedFourierTransport
open BoundedCharacteristicDerivatives FourierWeightedWindow ScaledCutoffDerivatives L1BandComparison
open scoped SchwartzMap FourierTransform ENNReal

variable {V W I : Type*} [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

omit [FiniteDimensional ℝ V] in
theorem arrayLaw_ae_norm_bound (ν : Measure V) [IsProbabilityMeasure ν]
    {A D : ℝ} (hν : ∀ᵐ x ∂ν,‖x‖≤A)
    (L : I→V→L[ℝ] W) (hL : ∀ i,‖L i‖≤D) :
    ∀ᵐ y ∂arrayLaw ν L,‖y‖≤(Fintype.card I:ℝ)*(D*A) := by
  have hM : Measurable (fun x : I→V=>∑ i,L i (x i)) := by fun_prop
  rw [arrayLaw,ae_map_iff hM.aemeasurable (measurableSet_le continuous_norm.measurable measurable_const)]
  have hPi (i : I) : ∀ᵐ x ∂Measure.pi (fun _ : I=>ν),‖x i‖≤A := by
    have hE := measurePreserving_eval (fun _ : I=>ν) i
    have hh : ∀ᵐ y ∂(Measure.pi (fun _ : I=>ν)).map (Function.eval i),‖y‖≤A := by
      rw [hE.map_eq]
      exact hν
    exact (ae_map_iff hE.measurable.aemeasurable
      (measurableSet_le continuous_norm.measurable measurable_const)).mp hh
  filter_upwards [ae_all_iff.mpr hPi] with x hx
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : I,D*A := Finset.sum_le_sum fun i _ =>
      ((L i).le_opNorm _).trans (mul_le_mul (hL i) (hx i) (norm_nonneg _)
        ((norm_nonneg (L i)).trans (hL i)))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

omit [FiniteDimensional ℝ V] in
theorem actual_band_weighted_bound (ν : Measure V) [IsProbabilityMeasure ν]
    {A D R : ℝ} (hA : 0≤A) (hD : 0≤D) (hR : 1≤R)
    (hν : ∀ᵐ x ∂ν,‖x‖≤A)
    (χ : 𝓢(W,ℂ)) (hχ : ∀ u,2≤‖u‖ → χ u=0) (k : ℕ) :
    ∃ C≥0,∀ (L : I→V→L[ℝ] W), (∀ i,‖L i‖≤D) →
      ∀ y,(1+‖y‖)^k*‖band (dilatedCutoff χ R) (arrayLaw ν L) y‖≤C := by
  obtain ⟨n,C,hC,hB⟩ := weighted_compact_window_bound (V:=W) k
  let U := 2*Real.pi*((Fintype.card I:ℝ)*(D*A))
  let S := ∑ j ∈ range (n+1),SchwartzMap.seminorm ℂ 0 j χ
  have hS : 0≤S := Finset.sum_nonneg fun _ _=>apply_nonneg _ _
  have hU : 0≤U := by dsimp only [U]; positivity
  let E := (2:ℝ)^n*S*(1+U)^n
  have hE : 0≤E := by dsimp only [E]; positivity
  refine ⟨C*(2*R)^n*E,by positivity,fun L hL y=>?_⟩
  let F (ξ : W) := dilatedCutoff χ R ξ*fourier (arrayLaw ν L) ξ
  have hR₀ : 0<R := zero_lt_one.trans_le hR
  have hCut : ContDiff ℝ (↑(⊤:ENat) : WithTop ENat) (dilatedCutoff χ R : W→ℂ) :=
    χ.smooth'.comp (contDiff_const.smul contDiff_id)
  have hSupp : tsupport F ⊆ closedBall (0:W) (2*R) := by
    refine closure_minimal (fun ξ hξ=>?_) isClosed_closedBall
    apply mem_closedBall_zero_iff.mpr
    by_contra hn
    have hAway : 2 ≤ ‖R⁻¹ • ξ‖ := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le),←div_eq_inv_mul]
      exact (le_div_iff₀ hR₀).mpr (le_of_not_ge hn)
    exact (Function.mem_support.mp hξ) (by dsimp [F,dilatedCutoff]; rw [hχ _ hAway,zero_mul])
  have hSupLaw := arrayLaw_ae_norm_bound ν hν L hL
  have hLaw := fourier_smooth_of_bounded (arrayLaw ν L) hSupLaw
  have hSmooth : ContDiff ℝ (↑(⊤:ENat) : WithTop ENat) F := hCut.mul hLaw
  have hCompact : HasCompactSupport F := (isCompact_closedBall (0:W) (2*R)).of_isClosed_subset isClosed_closure hSupp
  let f := hCompact.toSchwartzMap hSmooth
  have hBd (j : ℕ) (hj : j≤n) (ξ : W) (_hξ : ξ∈closedBall (0:W) (2*R)) :
      ‖iteratedFDeriv ℝ j (f:W→ℂ) ξ‖≤E := by
    change ‖iteratedFDeriv ℝ j F ξ‖≤_
    have hj' : (j:WithTop ENat)≤(↑(⊤:ENat) : WithTop ENat) :=
      WithTop.coe_le_coe.mpr (le_top (a:=(j:ENat)))
    refine (norm_iteratedFDeriv_mul_le hCut hLaw ξ hj').trans ?_
    have hInv : |R⁻¹|≤1 := by
      rw [abs_of_nonneg (inv_nonneg.mpr hR₀.le),inv_le_one₀ hR₀]
      exact hR
    have hX (l : ℕ) (hl : l≤n) : ‖iteratedFDeriv ℝ l (dilatedCutoff χ R) ξ‖≤S :=
      (norm_scaledCutoff_derivative_le χ hInv l ξ).trans
        (Finset.single_le_sum (fun j _=>apply_nonneg _ _) (mem_range.mpr (Nat.lt_succ_iff.mpr hl)))
    have hY (l : ℕ) (hl : l≤n) :
        ‖iteratedFDeriv ℝ l (fourier (arrayLaw ν L)) ξ‖≤(1+U)^n :=
      (fourier_iterated_derivative_le (arrayLaw ν L) (by positivity) hSupLaw l ξ).trans
        ((pow_le_pow_left₀ hU (le_add_of_nonneg_left zero_le_one) l).trans
          (pow_le_pow_right₀ (le_add_of_nonneg_right hU) hl))
    calc
      _ ≤ ∑ l∈range (j+1),(j.choose l:ℝ)*S*(1+U)^n := by
        apply Finset.sum_le_sum
        intro l hl
        have hl' := Nat.lt_succ_iff.mp (mem_range.mp hl)
        have hn : 0≤‖iteratedFDeriv ℝ (j-l) (fourier (arrayLaw ν L)) ξ‖ := norm_nonneg _
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hX l (hl'.trans hj)) (by positivity))
          (hY (j-l) ((Nat.sub_le _ _).trans hj)) hn (by positivity)
      _ = (2:ℝ)^j*S*(1+U)^n := by
        rw [←Finset.sum_mul,←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]
        norm_num
      _ ≤ E := by
        have H := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H hS) (by positivity)
  rw [band_eq_fourier_symbol]
  exact hB f (2*R) E (by linarith only [hR]) hE hSupp hBd y

#print axioms actual_band_weighted_bound
end PeakFlat.ActualWindowBound
