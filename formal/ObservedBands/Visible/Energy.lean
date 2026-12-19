import ObservedBands.Visible.Quadratic

/-! The integrated quadratic estimate for moving frequencies and
correlated amplitudes. The outer integration can use any measure. -/

noncomputable section
namespace Visible
open MeasureTheory Real Set Finset Filter Topology

variable {V I Ω : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype I]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace Ω]
  {ν : Measure V} [IsProbabilityMeasure ν] {K : Set V}

def energy (ν : Measure V) (μ : Measure Ω) (w : I → ℝ) (ξ : Ω → I → V)
    (f : Ω → I → V → ℂ) := ∫ t, power ν w (ξ t) (f t) ∂μ

theorem integrated (μ : Measure Ω) {w : I → ℝ} {ξ : Ω → I → V} {f : Ω → I → V → ℂ}
    {g : Ω → I → ℝ} {G : Finset V} {R δ a b D : ℝ}
    (hc : IsCompact K) (ha : ∀ᵐ x ∂ν, x∈K) (hd : 0≤δ) (hs : SmallAt ν K G R δ)
    (hw : ∀ i, 0≤w i) (h₁ : ∑ i, w i≤a) (h₂ : ∀ t, UnitCap w (ξ t) b)
    (hξ : ∀ t i j, ‖ξ t i-ξ t j‖≤R)
    (hf : ∀ t i, Amplitude K (f t i) (g t i))
    (hg : ∀ i, Integrable (fun t => (g t i)^2) μ)
    (he : ∀ i, ∫ t, (g t i)^2 ∂μ ≤ D) (ha' : 0≤a) (hb : 0≤b) :
    energy ν μ w ξ f ≤ 2*(a*δ+G.card*(2*b))*((∑ i, w i)*D) := by
  let Z := 2*(a*δ+G.card*(2*b))
  have hz : 0≤Z := by unfold Z; positivity
  have hi (i : I) : Integrable (fun t => w i*(g t i)^2) μ := (hg i).const_mul _
  have ht : Integrable (fun t => ∑ i, w i*(g t i)^2) μ :=
    integrable_finset_sum _ fun i _ => hi i
  calc
    _ ≤ ∫ t, Z*∑ i, w i*(g t i)^2 ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun t =>
        show 0≤power ν w (ξ t) (f t) from integral_nonneg fun _ => sq_nonneg _) (ht.const_mul Z)
      exact Eventually.of_forall fun t => power_bound hc ha hd hs hw h₁ (h₂ t) (hξ t) (hf t)
    _ ≤ _ := by
      rw [integral_const_mul,integral_finset_sum _ fun i _ => hi i,sum_mul]
      apply mul_le_mul_of_nonneg_left _ hz
      refine sum_le_sum fun i _ => ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (he i) (hw i)

theorem moving_energy (hc : IsCompact K) (ha : ∀ᵐ x ∂ν, x∈K) (hs : WeightedSparse ν K)
    {ε : ℝ} (hε : 0<ε) :
    ∃ β : ℝ, 0<β ∧ ∀ C : ℝ, ∀ᶠ M : ℝ in atTop,
    ∀ (μ : Measure Ω) (w : I → ℝ) (ξ : Ω → I → V)
      (f : Ω → I → V → ℂ) (g : Ω → I → ℝ) (a b D : ℝ),
      (∀ i, 0≤w i) → (∑ i, w i≤a) → (∀ t, UnitCap w (ξ t) b) →
      (∀ t i j, ‖ξ t i-ξ t j‖≤C*M) →
      (∀ t i, Amplitude K (f t i) (g t i)) →
      (∀ i, Integrable (fun t => (g t i)^2) μ) →
      (∀ i, ∫ t, (g t i)^2 ∂μ ≤ D) → 0≤a → 0≤b → 0≤D →
      energy ν μ w ξ f ≤ 2*(a*M^(-β)+M^ε*(2*b))*((∑ i, w i)*D) := by
  obtain ⟨β,hβ,h⟩ := hs ε hε
  refine ⟨β,hβ,fun C => ?_⟩
  filter_upwards [h C,eventually_gt_atTop (0:ℝ)] with M hM hp
  obtain ⟨G,hG,hs'⟩ := hM
  intro m w ξ f g a b D hw h₁ h₂ hξ hf hg he ha' hb hd
  have hv : SmallAt ν K G (C*M) (M^(-β)) := hs'
  refine (integrated m hc ha (by positivity) hv hw h₁ h₂ hξ hf hg he ha' hb).trans ?_
  have hsum : 0≤∑ i, w i := sum_nonneg fun i _ => hw i
  gcongr

end Visible
