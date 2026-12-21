import CutOverlaps.EliminationFormula

/-! Algebraic systems in the plane, including those
preserving a compact subset of the real axis. No return
or ordinary-report hypothesis is needed. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles

variable {A D : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D] {g : A → ℂ → ℂ} {I Ω K : Set ℂ}

theorem plane_algebraic (letters : Elimination.Letters g I) (compact : IsCompact I) (live : I.Nonempty) (conn : IsPreconnected I)
    (openΩ : IsOpen Ω) (sub : I ⊆ Ω)
    (forward : ∀ a, MapsTo (g a) I (interior I))
    (strict : ∀ a, ∀ x ∈ I, ∀ y ∈ I, x ≠ y → dist (g a x) (g a y) < dist x y)
    (small : ∀ a, ∀ x ∈ I, ‖deriv (g a) x‖ < 1)
    (inj : ∀ a, InjOn (g a) Ω) (smooth : ∀ a, DifferentiableOn ℂ (g a) Ω)
    (moves : ¬ ∃ x ∈ I, ∀ a, g a x = x) :
    ∃ r : Realized g I Bool, r.core = I ∧ r.outer ⊆ Ω ∧
      ∀ p : Process A, p.Positive → (r.observation.ratio p < 2 → FiniteAngles p r.observation polar) →
        r.Formula p 2 := by
  obtain ⟨r,core,outer⟩ := plane compact live openΩ sub forward strict small inj smooth
  refine ⟨r,core,outer,?_⟩
  intro p hp inputs
  have dim : (Fintype.card Bool:ℝ) = 2 := by simp
  rw [←dim]
  exact r.algebraic_dimension polar (Distortion.standard_plane _) p hp
    (by rw [core]; exact conn) moves (by rw [core]; exact letters) (by rw [dim]; exact inputs)

theorem axis_algebraic (letters : Elimination.Letters g I) (compact : IsCompact I) (conn : IsPreconnected I)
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
      ∀ p : Process A, p.Positive → (r.observation.ratio p < 1 → FiniteAngles p r.observation (modulus ℂ)) →
        r.Formula p 1 := by
  obtain ⟨r,core,outer,coded⟩ :=
    axis compact openΩ sub forward strict small inj smooth closed live inside inv real
  refine ⟨r,core,outer,coded,?_⟩
  intro p hp inputs
  have dim : (Fintype.card Unit:ℝ) = 1 := by simp
  rw [←dim]
  have moving : ¬ ∃ x ∈ I, ∀ a, g a x = x := by
    rw [←r.moving_iff]
    rintro ⟨z,fix⟩
    let w := Classical.arbitrary (Path A)
    have mem : (z:ℂ) ∈ K := by
      rw [←r.observation.pinned r.system.shrinking fix w]
      exact coded w
    exact moves ⟨z,mem,fun a => congrArg Subtype.val (fix a)⟩
  exact r.algebraic_dimension (modulus ℂ) (Distortion.standard_line _) p hp
    (by rw [core]; exact conn) moving (by rw [core]; exact letters) (by rw [dim]; exact inputs)

end CutOverlaps.Components.Realized
