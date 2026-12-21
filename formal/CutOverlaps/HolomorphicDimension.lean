import CutOverlaps.ComplexDiscs

/-! The complex-domain result, including real invariant axes.
Only the finite derivative experiment, ordinary reports and
the deterministic first-return counts remain as inputs in
the strictly subcritical case. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles

variable {A D : Type*} [MeasurableSpace A]
    {g : A → ℂ → ℂ} {I Z : Set ℂ}

attribute [local instance] outer_compact

variable [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D]

theorem holomorphic_dimension (r : Realized g I D) (f : Angles.Readout ℂ D)
    (standard : Distortion.Standard f r.observation) (p : Process A) (hp : p.Positive)
    (compact : IsCompact Z) (live : Z.Nonempty)
    (conn : IsPreconnected r.core) (sub : Z ⊆ r.core)
    (forward : ∀ a, MapsTo (g a) Z Z)
    (small : ∀ a, ∀ x ∈ Z, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ Z, ∀ a, g a x = x)
    (inputs : r.observation.ratio p < Fintype.card D →
      FiniteAngles p r.observation f ∧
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
      atTop (𝓝 0) ∧
    (∀ᵐ x ∂p.law, Tendsto (fun L : ℕ =>
      bits (p.law.real ((r.observation.coding.cell 0 L).atPoint x)) / L) atTop
        (𝓝 (min (Fintype.card D:ℝ) (rateOf r.system.inner p / r.observation.lyapunov p)))) ∧
    Ball.Hausdorff (r.observation.imageLaw p)
      (min (Fintype.card D:ℝ) (rateOf r.system.inner p / r.observation.lyapunov p)) := by
  have carrier := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace r.core)
  have smooth (a) : AnalyticOnNhd ℂ (g a) Z := by
    have diff : DifferentiableOn ℂ (g a) (interior r.outer) := by
      intro x hx
      obtain ⟨_,_,d⟩ := r.system.regular a x (interior_subset hx)
      exact d.hasDerivAt.differentiableAt.differentiableWithinAt
    exact (diff.analyticOnNhd isOpen_interior).mono (sub.trans r.system.inside)
  refine r.finite_dimension f standard p hp compact live carrier conn sub (Subset.refl _)
    forward smooth small moves ?_
  intro deficit
  obtain ⟨q,positive,ready⟩ := Zeros.off_discs r.system conn (live.mono sub)
  exact ⟨fun _ _ => ⟨q,positive,ready _⟩,inputs deficit⟩

end CutOverlaps.Components.Realized
