import CutOverlaps.Enlargement
import CutOverlaps.Univalent

/-! Compact cores of real or complex analytic systems. In
the plane the needed nonvanishing follows from holomorphic
injectivity on the given neighbourhood. -/

noncomputable section
open Set Filter Topology
namespace CutOverlaps.Components

variable {A : Type*} [Finite A]

theorem complex_enlargement {I Ω : Set ℂ} {g : A → ℂ → ℂ}
    (compact : IsCompact I) (openΩ : IsOpen Ω) (sub : I ⊆ Ω)
    (forward : ∀ a, MapsTo (g a) I (interior I))
    (strict : ∀ a, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → dist (g a x) (g a y) < dist x y)
    (small : ∀ a, ∀ x ∈ I, ‖deriv (g a) x‖ < 1)
    (inj : ∀ a, InjOn (g a) Ω) (smooth : ∀ a, DifferentiableOn ℂ (g a) Ω) :
    ∃ J ⊆ Ω, RegularSystem g I J := by
  apply enlarge compact openΩ sub forward strict small inj
  intro a x hx
  have near := openΩ.mem_nhds hx
  exact ⟨_,Univalent.holomorphic (smooth a) (inj a) near,
    ((smooth a).analyticAt near).hasStrictDerivAt⟩

theorem real_enlargement {I Ω : Set ℝ} {g : A → ℝ → ℝ}
    (compact : IsCompact I) (openΩ : IsOpen Ω) (sub : I ⊆ Ω)
    (forward : ∀ a, MapsTo (g a) I (interior I))
    (strict : ∀ a, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → dist (g a x) (g a y) < dist x y)
    (small : ∀ a, ∀ x ∈ I, ‖deriv (g a) x‖ < 1)
    (inj : ∀ a, InjOn (g a) Ω) (smooth : ∀ a, AnalyticOnNhd ℝ (g a) Ω)
    (nz : ∀ a, ∀ x ∈ Ω, deriv (g a) x ≠ 0) :
    ∃ J ⊆ Ω, RegularSystem g I J :=
  enlarge compact openΩ sub forward strict small inj
    (fun a x hx => ⟨_,nz a x hx,(smooth a x hx).hasStrictDerivAt⟩)

end CutOverlaps.Components
