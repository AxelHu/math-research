import ObservedBands.ShiftEnergy.Compose

/-! Energy control of actual Fourier amplitudes evaluated at moving
frequencies. The Lipschitz norm in the slow variable is majorized by
a continuous function of the central frequency alone. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible PeakFlat.ActualFourierLaw
universe v
variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [NormedAddCommGroup X] {Ω : Type v}
  [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure V} [IsFiniteMeasure ν]
  {A C D K Q : ℝ} {S : Set X} {E : Set V}

theorem fourier_transform (ν : Measure V) (ξ : V) :
    fourier ν ξ=transform ν (fun _ => 1) ξ := by
  simp only [fourier_eq_integral,transform,one_mul]

theorem move_energy {L : Ω → V} {a : Ω → X → ℂ} {u : Ω → X → V}
    (hh : Uniform.{v} E Q C) (hs : ∀ᵐ x ∂ν, ‖x‖≤Q) (hL : Measurable L)
    (hD : FixedEstimate ν μ L D) (hk : 0≤K)
    (ha : ∀ t, Amplitude S (a t) A) (hu : ∀ t, Displacement S E (u t) K) :
    ∃ g : V → ℝ, Continuous g ∧
      (∀ t, Amplitude S (fun x => a t x*fourier ν (L t+u t x)) (g (L t))) ∧
      SquareBound μ (fun t => g (L t)) ((A*(1+K))^2*C*D) := by
  obtain ⟨g,hg,hp,he⟩ := hh ν hs Ω μ L D hL hD _ (constant_good ν)
  refine ⟨fun ξ => A*(1+K)*g ξ,continuous_const.mul hg,?_,?_⟩
  · intro t
    simp_rw [fourier_transform]
    exact composition (u:=u t) (f:=fun y => transform ν (fun _ => 1) (L t+y)) (hp (L t)) (ha t) (hu t) hk
  rw [mul_assoc]
  exact he.scale _

end ShiftEnergy
