import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! Average the full band norm, retaining the exact two discard costs. -/
noncomputable section
namespace MultiplicativeConvolutions.AverageBadBand
open Filter MeasureTheory Set
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
theorem average_bound {L d : X→ℝ} (hL : Integrable L μ) (hd : Integrable d μ) (hd₀ : ∀ x,0≤d x)
    {B H : ℝ} (hB : 0≤B) (hH : 0≤H) (S : Set X) (hS : MeasurableSet S)
    (hAll : ∀ x,L x≤B) (hGood : ∀ x∉S,L x≤H+B*d x) :
    (∫ x,L x ∂μ) ≤ H+B*(∫ x,d x ∂μ)+B*μ.real S := by
  let e:=S.indicator (fun _ : X=>B)
  have he : Integrable e μ:=(integrable_const B).indicator hS
  have hi : (∫ x,e x ∂μ)=B*μ.real S:=by
    rw [integral_indicator hS];simp only [setIntegral_const,smul_eq_mul,mul_comm]
  calc
    _ ≤ ∫ x,(H+B*d x)+e x ∂μ := by
      apply integral_mono hL (((integrable_const H).add (hd.const_mul B)).add he)
      intro x
      change L x≤H+B*d x+e x
      by_cases hx : x∈S
      · dsimp only [e];rw [indicator_of_mem hx]
        exact (hAll x).trans (le_add_of_nonneg_left (add_nonneg hH (mul_nonneg hB (hd₀ x))))
      · dsimp only [e];rw [indicator_of_notMem hx,add_zero];exact hGood _ hx
    _ = _ :=by
      rw [integral_add (f:=fun x=>H+B*d x) (g:=e) ((integrable_const H).add (hd.const_mul B)) he,integral_add (f:=fun _=>H) (g:=fun x=>B*d x) (integrable_const H) (hd.const_mul B),
        integral_const_mul,integral_const,probReal_univ,one_smul,hi]
end MultiplicativeConvolutions.AverageBadBand
