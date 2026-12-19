import PeakFlat.FourierWeightedWindow
import Mathlib.Tactic

/-! Dilating a fixed cutoff to higher frequencies does not enlarge its
pointwise derivative bounds. -/
noncomputable section
namespace PeakFlat.ScaledCutoffDerivatives
open Module Metric Set
open scoped SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def dilatedCutoff (χ : 𝓢(V,ℂ)) (R : ℝ) (ξ : V) := χ (R⁻¹ • ξ)

def cutoffDifference (χ : 𝓢(V,ℂ)) (R ρ : ℝ) (ξ : V) :=
  dilatedCutoff χ R (ρ • ξ)-dilatedCutoff χ R ξ

theorem cutoffDifference_eq (χ : 𝓢(V,ℂ)) (R ρ : ℝ) :
    cutoffDifference χ R ρ=(fun ξ=>χ ((R⁻¹*ρ) • ξ)-χ (R⁻¹ • ξ)) := by
  funext ξ
  simp only [cutoffDifference,dilatedCutoff,mul_smul]

theorem cutoffDifference_smooth (χ : 𝓢(V,ℂ)) (R ρ : ℝ) :
    ContDiff ℝ (↑(⊤:ENat) : WithTop ENat) (cutoffDifference χ R ρ) := by
  rw [cutoffDifference_eq]
  exact (χ.smooth'.comp (contDiff_const.smul contDiff_id)).sub
    (χ.smooth'.comp (contDiff_const.smul contDiff_id))

theorem norm_scaledCutoff_derivative_le (χ : 𝓢(V,ℂ)) {s : ℝ} (hs : |s|≤1)
    (j : ℕ) (x : V) :
    ‖iteratedFDeriv ℝ j (fun ξ=>χ (s • ξ)) x‖≤SchwartzMap.seminorm ℂ 0 j χ := by
  rw [iteratedFDeriv_comp_const_smul _ (χ.smooth j),norm_smul,Real.norm_eq_abs,abs_pow]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hs)).trans
    (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ χ j _)

theorem cutoffDifference_derivatives_uniform (χ : 𝓢(V,ℂ)) (N : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ R ρ,1≤R → 0≤ρ → ρ≤1 →
      ∀ j≤N,∀ ξ,‖iteratedFDeriv ℝ j (cutoffDifference χ R ρ) ξ‖≤C := by
  let C := ∑ j∈Finset.range (N+1),2*SchwartzMap.seminorm ℂ 0 j χ
  have hCj (j : ℕ) : 0≤2*SchwartzMap.seminorm ℂ 0 j χ :=
    mul_nonneg (by norm_num) (apply_nonneg _ _)
  refine ⟨C,Finset.sum_nonneg (fun j _=>hCj j),fun R ρ hR hρ hρ₁ j hj ξ=>?_⟩
  have hR₀ : 0<R := by linarith only [hR]
  have hInv : |R⁻¹|≤1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr hR₀.le),inv_le_one₀ hR₀]
    exact hR
  have hMul : |R⁻¹*ρ|≤1 := by
    rw [abs_mul,abs_of_nonneg hρ]
    exact (mul_le_mul_of_nonneg_right hInv hρ).trans (by simpa only [one_mul] using hρ₁)
  have hF {s : ℝ} : ContDiff ℝ j (fun ξ=>χ (s • ξ)) :=
    (χ.smooth j).comp (contDiff_const.smul contDiff_id)
  rw [cutoffDifference_eq]
  change ‖iteratedFDeriv ℝ j ((fun u : V=>χ ((R⁻¹*ρ) • u)) - (fun u : V=>χ (R⁻¹ • u))) ξ‖≤C
  rw [iteratedFDeriv_sub hF hF,Pi.sub_apply]
  calc
    _ ≤ SchwartzMap.seminorm ℂ 0 j χ+SchwartzMap.seminorm ℂ 0 j χ :=
      (norm_sub_le _ _).trans (add_le_add (norm_scaledCutoff_derivative_le χ hMul j ξ)
        (norm_scaledCutoff_derivative_le χ hInv j ξ))
    _ = 2*SchwartzMap.seminorm ℂ 0 j χ := (two_mul _).symm
    _ ≤ C := Finset.single_le_sum (fun j _=>hCj j)
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))

#print axioms cutoffDifference_derivatives_uniform
end PeakFlat.ScaledCutoffDerivatives
