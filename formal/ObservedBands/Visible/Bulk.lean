import ObservedBands.Visible.Rates

/-! After fixing the large scale, the number of prefixes, frequency
space, supplementary rows and cell decomposition can all be selected.
The exponent and the starting scale are independent of these choices. -/

noncomputable section
namespace Visible
open MeasureTheory Finset Set Real Filter Topology
open scoped ENNReal NNReal

universe u v

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def CellEstimate (ν : Measure V) (K : Set V) (M k δ γ τ C : ℝ) : Prop :=
  ∀ (I : Type u) [Fintype I] (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω)
    (w : I → ℝ) (ξ : Ω → I → V) (f : Ω → I → V → ℂ) (g : Ω → I → ℝ)
    (A B J D : ℝ) (N : ℕ),
    0≤A → 0≤B → 0≤J → 0≤D → (N:ℝ)≤J*M^γ →
    (∀ i, 0≤w i) → (∑ i, w i ≤ A*M^(-k+τ)) →
    (∀ t, Transverse w (ξ t) M⁻¹ (B*M^(-k-3*δ)) N) →
    (∀ t i j, ‖ξ t i-ξ t j‖≤C*M) →
    (∀ t i, Amplitude K (f t i) (g t i)) →
    (∀ i, Integrable (fun t => (g t i)^2) μ) →
    (∀ i, ∫ t, (g t i)^2 ∂μ ≤ D*M^(2*τ)) →
    M^k*energy ν μ w ξ f ≤ bound A B J D*(∑ i, w i)*M^(-τ)

theorem bulk {ν : Measure V} [IsProbabilityMeasure ν] {K : Set V}
    (hc : IsCompact K) (ha : ∀ᵐ x ∂ν, x∈K) (hs : WeightedSparse ν K)
    {δ γ : ℝ} (hγ : 0≤γ) (h : γ<3*δ) :
    ∃ τ : ℝ, 0<τ ∧ ∀ C : ℝ, ∀ᶠ M : ℝ in atTop,
      ∀ k : ℝ, CellEstimate.{u,v} ν K M k δ γ τ C := by
  obtain ⟨ε,hε,he⟩ := exists_between (sub_pos.mpr h)
  obtain ⟨β,hβ,hG⟩ := hs ε hε
  obtain ⟨τ,hτ,h₁,h₂⟩ := choose_decay hβ (show γ+ε<3*δ by linarith only [he])
  refine ⟨τ,hτ,fun C => ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),hG C] with M hm hg
  have hp := zero_lt_one.trans_le hm
  obtain ⟨G,hw,hs'⟩ := hg
  have hv : SmallAt ν K G (C*M) (M^(-β)) := hs'
  intro k I _ Ω _ μ w ξ f g A B J D N hA hB hJ hD hn hw' ht hz hξ hf hi he'
  have hsum : 0≤∑ i, w i := sum_nonneg fun i _ => hw' i
  have hcap (t : Ω) := transverse_cap hw' (inv_pos.mpr hp) (hz t)
  have hq := integrated μ hc ha (by positivity) hv hw' ht hcap hξ hf hi he'
    (by positivity) (by positivity)
  exact (mul_le_mul_of_nonneg_left hq (by positivity : 0≤M^k)).trans
    (combined_decay hm hγ hA hB hD hJ hsum hn hw h₁ h₂)

variable [FiniteDimensional ℝ V] [Nontrivial V]

theorem self_similar_bulk {I : Type*} [Fintype I] (ν : Measure V) [IsProbabilityMeasure ν]
    (U : I → V ≃ₗᵢ[ℝ] V) (b : I → V) (p r : I → ℝ)
    (hp : ∀ i, 0<p i) (hm : ∑ i, p i=1) (hr : ∀ i, 0<r i ∧ r i<1)
    (hν : ν=∑ i, ENNReal.ofReal (p i) • ν.map (fun x => r i • U i x+b i))
    (hSpan : affineSpan ℝ ν.support=⊤)
    {δ γ : ℝ} (hγ : 0≤γ) (h : γ<3*δ) :
    ∃ τ : ℝ, 0<τ ∧ ∀ C : ℝ, ∀ᶠ M : ℝ in atTop,
      ∀ k : ℝ, CellEstimate.{u,v} ν ν.support M k δ γ τ C := by
  obtain ⟨⟨Q,_,hs⟩,_⟩ := PeakBridge.fourier_peak_flattening ν U b p r hp hm hr hν hSpan
  have hc : IsCompact ν.support := (isCompact_closedBall (0:V) (Q:ℝ)).of_isClosed_subset
    Measure.isClosed_support (fun x hx => mem_closedBall_zero_iff.mpr (hs x hx))
  exact bulk hc ν.support_mem_ae (self_similar_tests ν U b p r hp hm hr hν hSpan) hγ h

end Visible
