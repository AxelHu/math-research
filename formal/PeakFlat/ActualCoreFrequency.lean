import PeakFlat.UniformCentralArray
import PeakFlat.ScaledCutoffDerivatives
import Mathlib.Tactic

/-! The actual normalized array Taylor estimate is uniform on every fixed
frequency ball. The dilated cutoff is eventually identically one there. -/
noncomputable section
namespace PeakFlat.ActualCoreFrequency
open Set MeasureTheory Measure Filter Topology Metric Module
open ActualFourierLaw ActualArray CenteredTaylor CentralArrayGaussian ScaledCutoffDerivatives
open scoped RealInnerProductSpace SchwartzMap ENNReal

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

theorem actual_array_compact_frequency_error {I : Type*} [Fintype I] [Nonempty I]
    (ν : Measure V) [IsProbabilityMeasure ν] (L : I→V→L[ℝ] W)
    {A D r : ℝ} (hA : 0≤A) (hD : 0≤D) (hr : 0≤r)
    (hν : ∀ᵐ x ∂ν,‖x‖≤A) (hL : ∀ i,‖(L i).adjoint‖≤D/Real.sqrt (Fintype.card I))
    (hCenter : ∀ v : V,(∫ x,phaseArg v x ∂ν)=0)
    (hSmall : 2*Real.pi*A*D*r≤Real.sqrt (Fintype.card I))
    (ξ : W) (hξ : ‖ξ‖≤r) :
    ‖fourier (arrayLaw ν L) ξ-arrayGaussianSymbol ν L ξ‖≤
      2*(2*Real.pi*A*D*r)^3/Real.sqrt (Fintype.card I) := by
  let S := Real.sqrt (Fintype.card I)
  have hS : 0<S := Real.sqrt_pos.2 (Nat.cast_pos.mpr Fintype.card_pos)
  have hBound (i : I) : ∀ᵐ x ∂ν,
      |phaseArg ((L i).adjoint ξ) x|≤(2*Real.pi*A*D*r)/S := by
    filter_upwards [hν] with x hx
    have h₁ : ‖(L i).adjoint ξ‖≤(D/S)*r :=
      ((L i).adjoint.le_opNorm ξ).trans (mul_le_mul (hL i) hξ (norm_nonneg _)
        (div_nonneg hD hS.le))
    unfold phaseArg
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    calc
      _ ≤ (2*Real.pi)*(‖x‖*‖(L i).adjoint ξ‖) := mul_le_mul_of_nonneg_left
        (abs_real_inner_le_norm _ _) (by positivity)
      _ ≤ (2*Real.pi)*(A*((D/S)*r)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hx h₁ (norm_nonneg _) hA) (by positivity)
      _ = _ := by ring
  exact actual_array_normalized_error ν L ξ (by positivity) hSmall hBound
    (fun i=>hCenter ((L i).adjoint ξ))

theorem actual_uniform_core_with_dilated_cutoff {A : ℕ→Type*}
    (ν : Measure V) [IsProbabilityMeasure ν] (L : ∀ n,A n→Fin (n+1)→V→L[ℝ] W)
    (χ : 𝓢(W,ℂ)) (hχ : ∀ u,‖u‖≤1 → χ u=1)
    {D Q K : ℝ} (hD : 0≤D) (hQ : 0≤Q) (hK : 0<K)
    (hν : ∀ᵐ x ∂ν,‖x‖≤Q)
    (hL : ∀ n x i,‖(L n x i).adjoint‖≤D/Real.sqrt ((n:ℝ)+1))
    (hCenter : ∀ v : V,(∫ x,phaseArg v x ∂ν)=0) :
    ∀ r ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,∀ x u,‖u‖≤r →
      ‖dilatedCutoff χ (K*Real.sqrt ((n:ℝ)+1)) u*fourier (arrayLaw ν (L n x)) u-
        arrayGaussianSymbol ν (L n x) u‖≤ε := by
  intro r ε he
  by_cases hr : 0≤r
  · let c := 2*Real.pi*Q*D*r
    have hc : 0≤c := by positivity
    have hNat : Tendsto (fun n : ℕ=>(n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hS : Tendsto (fun n : ℕ=>Real.sqrt ((n:ℝ)+1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hNat
    have hE : Tendsto (fun n : ℕ=>2*c^3/(Real.sqrt ((n:ℝ)+1))) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using
        ((tendsto_inv_atTop_zero.comp hS).const_mul (2*c^3))
    filter_upwards [hS.eventually_ge_atTop c,hS.eventually_ge_atTop (r/K),
      hE.eventually_lt_const he] with n hn hn' hne x u hu
    have hS₀ : 0<Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have hCut : dilatedCutoff χ (K*Real.sqrt ((n:ℝ)+1)) u=1 := by
      apply hχ
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),←div_eq_inv_mul]
      exact (div_le_one₀ (mul_pos hK hS₀)).mpr
        (hu.trans (by rw [mul_comm]; exact (div_le_iff₀ hK).mp hn'))
    rw [hCut,one_mul]
    have hErr := actual_array_compact_frequency_error ν (L n x) hQ hD hr hν
      (fun i=>by simpa only [Fintype.card_fin,Nat.cast_succ] using hL n x i) hCenter
      (by simpa only [Fintype.card_fin,Nat.cast_succ] using hn) u hu
    exact hErr.trans (by simpa only [Fintype.card_fin,Nat.cast_succ,c] using hne.le)
  · exact Eventually.of_forall (fun _ _ u hu=>False.elim (hr ((norm_nonneg u).trans hu)))


theorem actual_uniform_core_for_card_tending {I A : ℕ→Type*} [∀ n,Fintype (I n)] [∀ n,Nonempty (I n)]
    (ν : Measure V) [IsProbabilityMeasure ν] (L : ∀ n,A n→I n→V→L[ℝ] W)
    (χ : 𝓢(W,ℂ)) (hχ : ∀ u,‖u‖≤1 → χ u=1)
    {D Q K : ℝ} (hD : 0≤D) (hQ : 0≤Q) (hK : 0<K)
    (hν : ∀ᵐ x ∂ν,‖x‖≤Q)
    (hL : ∀ n x i,‖(L n x i).adjoint‖≤D/Real.sqrt (Fintype.card (I n):ℝ))
    (hCenter : ∀ v : V,(∫ x,phaseArg v x ∂ν)=0)
    (hnCard : Tendsto (fun n : ℕ=>(Fintype.card (I n):ℝ)) atTop atTop) :
    ∀ r ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,∀ x u,‖u‖≤r →
      ‖dilatedCutoff χ (K*Real.sqrt (Fintype.card (I n):ℝ)) u*fourier (arrayLaw ν (L n x)) u-
        arrayGaussianSymbol ν (L n x) u‖≤ε := by
  intro r ε he
  by_cases hr : 0≤r
  · let c := 2*Real.pi*Q*D*r
    have hc : 0≤c := by positivity
    have hS : Tendsto (fun n : ℕ=>Real.sqrt (Fintype.card (I n):ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp hnCard
    have hE : Tendsto (fun n : ℕ=>2*c^3/(Real.sqrt (Fintype.card (I n):ℝ))) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using
        ((tendsto_inv_atTop_zero.comp hS).const_mul (2*c^3))
    filter_upwards [hS.eventually_ge_atTop c,hS.eventually_ge_atTop (r/K),
      hE.eventually_lt_const he] with n hn hn' hne x u hu
    have hS₀ : 0<Real.sqrt (Fintype.card (I n):ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hCut : dilatedCutoff χ (K*Real.sqrt (Fintype.card (I n):ℝ)) u=1 := by
      apply hχ
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (by positivity)),←div_eq_inv_mul]
      exact (div_le_one₀ (mul_pos hK hS₀)).mpr
        (hu.trans (by rw [mul_comm]; exact (div_le_iff₀ hK).mp hn'))
    rw [hCut,one_mul]
    have hErr := actual_array_compact_frequency_error ν (L n x) hQ hD hr hν
      (hL n x) hCenter hn u hu
    exact hErr.trans (by simpa only [c] using hne.le)
  · exact Eventually.of_forall (fun _ _ u hu=>False.elim (hr ((norm_nonneg u).trans hu)))

#print axioms actual_uniform_core_with_dilated_cutoff
end PeakFlat.ActualCoreFrequency
