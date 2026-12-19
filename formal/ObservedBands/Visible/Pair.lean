import ObservedBands.Visible.Symmetric

/-! Pairing two actual modulated amplitudes. -/

noncomputable section
namespace Visible
open MeasureTheory Real Finset Set PeakFlat.LowPassSchwartz
open scoped ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] {K : Set V}
  {f g : V → ℂ} {A B : ℝ}

def pair (f g : V → ℂ) (x : V) := f x*conj (g x)

theorem pair_norm (hf : Amplitude K f A) (hg : Amplitude K g B)
    {x : V} (hx : x∈K) : ‖pair f g x‖≤A*B := by
  rw [pair,norm_mul,RCLike.norm_conj]
  exact mul_le_mul (hf.bounded x hx) (hg.bounded x hx) (norm_nonneg _) hf.nonnegative

theorem pair_control (hf : Amplitude K f A) (hg : Amplitude K g B) :
    Amplitude K (pair f g) (2*A*B) := by
  have ha := hf.nonnegative
  have hb := hg.nonnegative
  refine ⟨by positivity,fun x hx => (pair_norm hf hg hx).trans ?_,?_⟩
  · linarith only [mul_nonneg ha hb]
  intro x hx y hy
  have he : pair f g x-pair f g y =
      (f x-f y)*conj (g x)+f y*conj (g x-g y) := by
    rw [pair,pair,map_sub]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj,RCLike.norm_conj]
  have h₁ := mul_le_mul (hf.regular x hx y hy) (hg.bounded _ hx)
    (norm_nonneg _) (by positivity)
  have h₂ := mul_le_mul (hf.bounded _ hy) (hg.regular x hx y hy) (norm_nonneg _) ha
  linarith only [h₁,h₂]

variable [InnerProductSpace ℝ V] [MeasurableSpace V] {ν : Measure V}
    [IsProbabilityMeasure ν]

def SmallAt (ν : Measure V) (K : Set V) (G : Finset V) (R δ : ℝ) : Prop :=
  ∀ ξ, ‖ξ‖≤R → ¬Covered G ξ → ∀ (f : V → ℂ) (A : ℝ),
    Amplitude K f A → ‖transform ν f ξ‖ ≤ A*δ

theorem pair_bound {G : Finset V} {R δ : ℝ} (ha : ∀ᵐ x ∂ν, x∈K)
    (hf : Amplitude K f A) (hg : Amplitude K g B) (hd : 0≤δ)
    (hs : SmallAt ν K G R δ) {ξ : V} (hξ : ‖ξ‖≤R) :
    ‖transform ν (pair f g) ξ‖ ≤ majorant G δ ξ * A * B := by
  have hp := mul_nonneg hf.nonnegative hg.nonnegative
  unfold majorant
  by_cases he : Covered G ξ
  · have hu : ∀ᵐ x ∂ν, ‖pair f g x * phase ξ x‖ ≤ A*B := by
      filter_upwards [ha] with x hx
      rw [norm_mul,phase_norm,mul_one]
      exact pair_norm hf hg hx
    have ht : ‖transform ν (pair f g) ξ‖ ≤ A*B := by
      simpa only [transform,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hu
    linarith only [ht,hp,mul_le_mul_of_nonneg_right (covers he) hp,mul_nonneg hd hp]
  · have ht := hs ξ hξ he _ _ (pair_control hf hg)
    linarith only [ht,mul_nonneg (hits_nonneg G ξ) hp]

end Visible
