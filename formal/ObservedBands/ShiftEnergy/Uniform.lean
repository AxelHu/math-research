import ObservedBands.ShiftEnergy.Absorb

/-! The loss in passing from fixed shifts to a supremum and a
Lipschitz seminorm is uniform in both measures and the sampling map. -/

noncomputable section
namespace ShiftEnergy
open MeasureTheory Real Filter Topology Set Visible Finset
universe v

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype ι]
  {E : Set V} {Q : ℝ}

def Uniform (E : Set V) (Q C : ℝ) : Prop :=
  ∀ (ν : Measure V) [IsFiniteMeasure ν], (∀ᵐ x ∂ν, ‖x‖≤Q) →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
      (L : Ω → V) (D : ℝ), Measurable L → FixedEstimate ν μ L D →
      ∀ f, Good ν f → ∃ g : V → ℝ, Continuous g ∧
        (∀ ξ, Amplitude E (fun y => transform ν f (ξ+y)) (g ξ)) ∧
        SquareBound μ (fun t => g (L t)) (C*D)

theorem uniform_shift (b : OrthonormalBasis ι ℝ V) (hq : 0<Q)
    (hc : IsCompact E) (he : E.Nonempty) (hv : Convex ℝ E) :
    ∃ C : ℝ, 0≤C ∧ Uniform.{v} E Q C := by
  obtain ⟨r,T,_,ht,hr⟩ := choose_net hc (Fintype.card ι) Q
  let A : ℝ := 2+2*(2*π*Q)^2*(Fintype.card ι:ℝ)^2
  have ha : 0≤A := by unfold A; positivity
  refine ⟨A*(4*(T.card:ℝ)^2),by positivity,?_⟩
  intro ν _ hs Ω _ μ _ L D hL hD f hf
  have hb := envelope_cost b hq hs hc he hL hf μ
  refine ⟨_,envelope_continuous b hq hs hc hf,amplitude b hq hs he hv hf,hb.1,?_⟩
  rw [mul_assoc A]
  exact hb.2.trans (mul_le_mul_of_nonneg_left (absorb b hq hs hL hc he hv hD ht hr) ha)

end ShiftEnergy
