import CutOverlaps.HolomorphicDimension

/-! Actual planar and real-axis constructions. The realization
is chosen before varying the source probability law. No
coordinate standardness or extra analytic hypothesis remains. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles

variable {A D : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D] {g : A → ℂ → ℂ} {I Ω K : Set ℂ}

def Subcritical (r : Realized g I D) (f : Angles.Readout ℂ D) (p : Process A) : Prop :=
  FiniteAngles p r.observation f ∧
  OrdinaryReports r.system.inner p (r.observation.projectionEntropy p) ∧
  ∃ B c₀ : ℝ, ∃ ℓ : ℕ, 1 ≤ B ∧ 0 < c₀ ∧ 0 < ℓ ∧
    SectionLaw r.system.extension B c₀ ℓ

def Formula (r : Realized g I D) (p : Process A) (d : ℝ) : Prop :=
    0 < r.observation.lyapunov p ∧
    0 ≤ r.observation.projectionEntropy p ∧
    r.observation.projectionEntropy p ≤ rateOf r.system.inner p ∧
    Tendsto (fun n : ℕ => entropyOf p (originalLabel g I n) / (n:ℝ)) atTop
      (𝓝 (rateOf r.system.inner p)) ∧
    r.observation.ratio p = min d
      (rateOf r.system.inner p / r.observation.lyapunov p) ∧
    UniformProfile p r.observation.coding
      (min d (rateOf r.system.inner p / r.observation.lyapunov p)) ∧
    Tendsto (fun L : ℕ => entropyOf p (r.observation.coding.cell 0 L) / L) atTop
      (𝓝 (min d (rateOf r.system.inner p / r.observation.lyapunov p))) ∧
    Tendsto (fun L : ℕ => ∫ x, |bits (p.law.real ((r.observation.coding.cell 0 L).atPoint x)) / L -
      min d (rateOf r.system.inner p / r.observation.lyapunov p)| ∂p.law)
      atTop (𝓝 0) ∧
    (∀ᵐ x ∂p.law, Tendsto (fun L : ℕ =>
      bits (p.law.real ((r.observation.coding.cell 0 L).atPoint x)) / L) atTop
        (𝓝 (min d (rateOf r.system.inner p / r.observation.lyapunov p)))) ∧
    Ball.Hausdorff (r.observation.imageLaw p)
      (min d (rateOf r.system.inner p / r.observation.lyapunov p))

theorem plane_dimension (compact : IsCompact I) (live : I.Nonempty) (conn : IsPreconnected I)
    (openΩ : IsOpen Ω) (sub : I ⊆ Ω)
    (forward : ∀ a, MapsTo (g a) I (interior I))
    (strict : ∀ a, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → dist (g a x) (g a y) < dist x y)
    (small : ∀ a, ∀ x ∈ I, ‖deriv (g a) x‖ < 1)
    (inj : ∀ a, InjOn (g a) Ω) (smooth : ∀ a, DifferentiableOn ℂ (g a) Ω)
    (moves : ¬ ∃ x ∈ I, ∀ a, g a x = x) :
    ∃ r : Realized g I Bool, r.core = I ∧ r.outer ⊆ Ω ∧
      ∀ p : Process A, p.Positive → (r.observation.ratio p < 2 → r.Subcritical polar p) →
        r.Formula p 2 := by
  obtain ⟨r,core,outer⟩ := plane compact live openΩ sub forward strict small inj smooth
  refine ⟨r,core,outer,?_⟩
  intro p hp inputs
  have dim : (Fintype.card Bool:ℝ) = 2 := by simp
  rw [←dim]
  exact r.holomorphic_dimension polar (Distortion.standard_plane _) p hp compact live
    (by rw [core]; exact conn) r.contains
    (fun a _ h => interior_subset (forward a h)) small moves (by rw [dim]; exact inputs)

theorem axis_dimension (compact : IsCompact I) (conn : IsPreconnected I)
    (openΩ : IsOpen Ω) (sub : I ⊆ Ω)
    (forward : ∀ a, MapsTo (g a) I (interior I))
    (strict : ∀ a, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → dist (g a x) (g a y) < dist x y)
    (small : ∀ a, ∀ x ∈ I, ‖deriv (g a) x‖ < 1)
    (inj : ∀ a, InjOn (g a) Ω) (smooth : ∀ a, DifferentiableOn ℂ (g a) Ω)
    (closed : IsClosed K) (live : K.Nonempty) (inside : K ⊆ I)
    (inv : ∀ a, MapsTo (g a) K K) (real : ∀ x ∈ K, x.im = 0)
    (moves : ¬ ∃ x ∈ K, ∀ a, g a x = x) :
    ∃ r : Realized g I Unit, r.core = I ∧ r.outer ⊆ Ω ∧
      (∀ w, (r.observation.point w).val ∈ K) ∧
      ∀ p : Process A, p.Positive → (r.observation.ratio p < 1 → r.Subcritical (modulus ℂ) p) →
        r.Formula p 1 := by
  obtain ⟨r,core,outer,coded⟩ :=
    axis compact openΩ sub forward strict small inj smooth closed live inside inv real
  refine ⟨r,core,outer,coded,?_⟩
  intro p hp inputs
  have dim : (Fintype.card Unit:ℝ) = 1 := by simp
  rw [←dim]
  exact r.holomorphic_dimension (modulus ℂ) (Distortion.standard_line _) p hp
    (compact.of_isClosed_subset closed inside) live (by rw [core]; exact conn)
    (inside.trans r.contains) inv (fun a x hx => small a x (inside hx)) moves
    (by rw [dim]; exact inputs)

end CutOverlaps.Components.Realized
