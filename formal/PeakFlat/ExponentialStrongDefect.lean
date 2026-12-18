import PeakFlat.StrongAnnulusWitness
import PeakFlat.WeightedArrayDefect
import PeakFlat.ExponentialWindowRate
import Mathlib.Tactic

/-! The genuine signed-window defect decays like t^(b*m), with the
exact number of strong blocks, uniformly over the normalized arrays. -/
noncomputable section
namespace PeakFlat.ExponentialStrongDefect
open MeasureTheory Measure Filter Finset
open ActualFourierLaw ActualMeshRate ActualArray SignedFourierTransport ScaledCutoffDerivatives
open StrongAnnulusWitness WeightedArrayDefect ExponentialWindowRate
open scoped SchwartzMap ENNReal

variable {V W I : Type*} [Fintype I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [Nontrivial W]
  [MeasurableSpace W] [BorelSpace W]

theorem strong_window_defect_uniform (ν : Measure V) [IsProbabilityMeasure ν]
    (χ : 𝓢(W,ℂ)) (h₁ : ∀ u,‖u‖≤1 → χ u=1) (h₂ : ∀ u,2≤‖u‖ → χ u=0)
    (k : ℕ) (B : I→W→L[ℝ] V) {b : ℕ} (hb : 0<b)
    (hB : ∀ x≠0,∃ G : Finset I,b≤G.card ∧ ∀ i∈G,B i x≠0)
    {Q D a ρ t₀ t : ℝ} (hQ : 0≤Q) (hD : 0≤D) (ha : 0<a)
    (hρ : 0<ρ) (hρ₁ : ρ≤1)
    (hν : ∀ᵐ x ∂ν,‖x‖≤Q) (ht₀ : 0<t₀) (hpeak : peakHeight ν<t₀) (htt : t₀<t) (ht₁ : t≤1) :
    ∃ K≥1,∀ᶠ m : ℕ in atTop,∀ (L : (Σ _ : Fin m,I)→V→L[ℝ] W),
      (∀ i,‖L i‖≤D) →
      (∀ j i x,(a/Real.sqrt (m:ℝ))*‖B i x‖≤‖(L ⟨j,i⟩).adjoint x‖) →
      ∀ y,(1+‖y‖)^k*
        ‖band (fun ξ=>dilatedCutoff χ (K*Real.sqrt (m:ℝ)) (ρ • ξ)) (arrayLaw ν L) y-
          band (dilatedCutoff χ (K*Real.sqrt (m:ℝ))) (arrayLaw ν L) y‖≤t^(b*m) := by
  obtain ⟨K,hK,hGood⟩ := strong_annulus_witness ν B hB ha hpeak
  obtain ⟨n,C,hC,hWin⟩ := actual_array_window_defect_uniform (V:=V) χ h₁ h₂ k
  let A := 2*K/ρ
  let E := (2*Real.pi*(D*Q)/t₀)*(Fintype.card I:ℝ)
  let P := C*A^n*(1+E)^n
  have hA : 0≤A := by dsimp only [A]; positivity
  have hE : 0≤E := by dsimp only [E]; positivity
  have hNat : Tendsto (fun m : ℕ=>(m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hbR : 0<(b:ℝ) := Nat.cast_pos.mpr hb
  have hAbs := hNat.eventually
    (eventual_polynomial_absorbed_by_exponential P (↑(2*n):ℝ) hbR ht₀ htt)
  refine ⟨K,hK,?_⟩
  filter_upwards [hAbs,eventually_ge_atTop (1:ℕ)] with m hm hm₁ L hL hStrong y
  have hmR : 1≤(m:ℝ) := by exact_mod_cast hm₁
  have hm0 : 0<m := zero_lt_one.trans_le hm₁
  let S := Real.sqrt (m:ℝ)
  have hS : 1≤S := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hmR
  have hSm : S≤m := (Real.sqrt_le_sqrt (show (m:ℝ)≤(m:ℝ)^2 by nlinarith only [mul_le_mul_of_nonneg_left hmR (by positivity : 0≤(m:ℝ))])).trans_eq
    (Real.sqrt_sq (by positivity))
  have hKS : 1≤K*S := one_le_mul_of_one_le_of_one_le hK hS
  have hAi : 2*(K*S)/ρ≤A*(m:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hSm hA
    simpa only [A,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using H
  have hF : (Fintype.card (Σ _ : Fin m,I) : ℝ)=(Fintype.card I:ℝ)*(m:ℝ) := by
    exact_mod_cast (show Fintype.card (Σ _ : Fin m,I)=Fintype.card I*m by
      simp [Fintype.card_sigma,mul_comm])
  have hEi : 1+2*Real.pi*(D*Q)/t₀*Fintype.card (Σ _ : Fin m,I)≤(1+E)*(m:ℝ) := by
    rw [hF,←mul_assoc]
    change 1+E*(m:ℝ)≤(1+E)*(m:ℝ)
    linarith only [hmR]
  have H := hWin ν L Q D t₀ ρ (K*S) (b*m) hQ hν hD hL ht₀ (htt.le.trans ht₁) hρ hρ₁ hKS
    (fun ξ hξ _=>hGood m hm0 L hStrong ξ hξ) y
  refine H.trans ?_
  calc
    _ ≤ C*(A*(m:ℝ))^n*((1+E)*(m:ℝ))^n*t₀^(b*m) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hAi n) hC)
          (pow_le_pow_left₀ (by positivity) hEi n) (by positivity) (by positivity)) (by positivity)
    _ = P*(m:ℝ)^(2*n)*t₀^(b*m) := by
      rw [mul_pow,mul_pow,two_mul,pow_add]
      dsimp only [P]
      ring
    _ ≤ _ := by
      have H' : P*(m:ℝ)^((↑(2*n)):ℝ)*t₀^((b:ℝ)*(m:ℝ))≤t^((b:ℝ)*(m:ℝ)) := hm
      rw [Real.rpow_natCast,←Nat.cast_mul,Real.rpow_natCast,Real.rpow_natCast] at H'
      exact H'

#print axioms strong_window_defect_uniform
end PeakFlat.ExponentialStrongDefect
