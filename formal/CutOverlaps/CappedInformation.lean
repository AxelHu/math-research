import CutOverlaps.InformationLimit

/-! A formula for the entropy dimension of the actual coded
measure. The four additional analytic inputs are only needed
strictly below the ambient dimension. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles

variable {A 𝕜 D : Type*} [RCLike 𝕜] [MeasurableSpace A]
    {g : A → 𝕜 → 𝕜} {I Z T : Set 𝕜}

attribute [local instance] outer_compact

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D]

theorem capped_information (r : Realized g I D) (f : Angles.Readout 𝕜 D)
    (standard : Distortion.Standard f r.observation) (p : Process A) (hp : p.Positive)
    (compact : IsCompact Z) (live : Z.Nonempty) (carrier : IsCompact T)
    (conn : IsPreconnected T) (sub : Z ⊆ T) (inside : T ⊆ r.core)
    (forward : ∀ a, MapsTo (g a) Z Z)
    (smooth : ∀ a, AnalyticOnNhd 𝕜 (g a) Z)
    (small : ∀ a, ∀ x ∈ Z, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ Z, ∀ a, g a x = x)
    (inputs : r.observation.ratio p < Fintype.card D →
      (∀ a : ℕ, 0 < a → ∃ q : ℕ, 0 < q ∧ OffDiscs r.system (a+3) q) ∧
      AngularInput p r.observation f ∧
      OrdinaryReports r.system.inner p (r.observation.projectionEntropy p) ∧
      ∃ B c₀ : ℝ, ∃ ℓ : ℕ, 1 ≤ B ∧ 0 < c₀ ∧ 0 < ℓ ∧
        SectionLaw r.system.extension B c₀ ℓ) :
    0 < r.observation.lyapunov p ∧
    0 ≤ r.observation.projectionEntropy p ∧
    r.observation.projectionEntropy p ≤ rateOf r.system.inner p ∧
    Tendsto (fun n : ℕ => entropyOf p (originalLabel g I n) / (n:ℝ)) atTop
      (𝓝 (rateOf r.system.inner p)) ∧
    r.observation.ratio p = min (Fintype.card D:ℝ)
      (rateOf r.system.inner p / r.observation.lyapunov p) ∧
    UniformProfile p r.observation.coding
      (min (Fintype.card D:ℝ) (rateOf r.system.inner p / r.observation.lyapunov p)) ∧
    Tendsto (fun L : ℕ => entropyOf p (r.observation.coding.cell 0 L) / L) atTop
      (𝓝 (min (Fintype.card D:ℝ) (rateOf r.system.inner p / r.observation.lyapunov p))) ∧
    Tendsto (fun L : ℕ => ∫ x, |bits (p.law.real ((r.observation.coding.cell 0 L).atPoint x)) / L -
      min (Fintype.card D:ℝ) (rateOf r.system.inner p / r.observation.lyapunov p)| ∂p.law)
      atTop (𝓝 0) := by
  obtain ⟨pos,nn,lower,converges,eq,profile,limit⟩ :=
    r.capped f standard p hp compact live carrier conn sub inside forward smooth small moves inputs
  have incl := sub.trans inside
  obtain ⟨d⟩ := Distortion.analytic r.system compact (incl.trans r.system.sub) forward smooth small
  refine ⟨pos,nn,lower,converges,eq,profile,limit,?_⟩
  rw [←eq]
  exact r.observation.information_limit d live incl p

end CutOverlaps.Components.Realized
