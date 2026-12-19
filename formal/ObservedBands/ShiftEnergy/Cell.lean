import ObservedBands.ShiftEnergy.Move

/-! Insert the actual Fourier amplitudes into the bulk estimate.
The hypothesis on the tail is only a fixed-map energy estimate,
uniform over weights bounded by one. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible PeakFlat.ActualFourierLaw
universe u v
variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [MeasurableSpace X] {I : Type u} [Fintype I] {Ω : Type v}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure V} [IsFiniteMeasure ν]
  {σ : Measure X} {A B J H C D K P Q M k δ γ τ : ℝ} {S : Set X} {E : Set V} {N : ℕ}

def wave (ν : Measure V) (L : I → Ω → V) (a : I → Ω → X → ℂ)
    (u : I → Ω → X → V) (t : Ω) (i : I) (x : X) :=
  a i t x*fourier ν (L i t+u i t x)

theorem shifted_cell {w : I → ℝ} {ξ : Ω → I → X}
    {L : I → Ω → V} {a : I → Ω → X → ℂ} {u : I → Ω → X → V}
    (hcell : CellEstimate.{u,v} σ S M k δ γ τ C) (hh : Uniform.{v} E Q H)
    (hH : 0≤H) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q)
    (hA : 0≤A) (hB : 0≤B) (hJ : 0≤J) (hD : 0≤D) (hk : 0≤K) (hn : (N:ℝ)≤J*M^γ)
    (hw : ∀ i, 0≤w i) (ht : ∑ i, w i≤A*M^(-k+τ))
    (hz : ∀ t, Transverse w (ξ t) M⁻¹ (B*M^(-k-3*δ)) N)
    (hξ : ∀ t i j, ‖ξ t i-ξ t j‖≤C*M)
    (hL : ∀ i, Measurable (L i)) (he : ∀ i, FixedEstimate ν μ (L i) (D*M^(2*τ)))
    (ha : ∀ i t, Amplitude S (a i t) P) (hu : ∀ i t, Displacement S E (u i t) K) :
    M^k*energy σ μ w ξ (wave ν L a u) ≤
      bound A B J ((P*(1+K))^2*H*D)*(∑ i, w i)*M^(-τ) := by
  choose g _ hg hb using fun i => move_energy hh hs (hL i) (he i) hk (ha i) (hu i)
  refine hcell I Ω μ w ξ _ (fun t i => g i (L i t)) A B J _ N hA hB hJ (by positivity)
    hn hw ht hz hξ (fun t i => hg i t) (fun i => (hb i).1) ?_
  intro i
  rw [mul_assoc _ D]
  exact (hb i).2

end ShiftEnergy
