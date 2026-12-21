import CutOverlaps.RealRemote

/-! The entire family of point tests on a connected complex
core. The phase can be fixed freely. Exposing the family lets
us use its point tests in the original real presentation. -/

noncomputable section
open Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.Realized
open Geometric Angles

attribute [local instance] outer_compact

variable {A D : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype D] {g : A → ℂ → ℂ} {I Z : Set ℂ}

theorem holomorphic_tests (q : Realized g I D) (f : Angles.Readout ℂ D)
    (standard : Distortion.Standard f q.observation) (p : Process A) (hp : p.Positive)
    (compact : IsCompact Z) (live : Z.Nonempty) (sub : Z ⊆ q.core)
    (conn : IsPreconnected q.core)
    (forward : ∀ a, MapsTo (g a) Z Z)
    (smooth : ∀ a, AnalyticOnNhd ℂ (g a) Z)
    (small : ∀ a, ∀ x ∈ Z, ‖deriv (g a) x‖ < 1)
    (moves : ¬ ∃ x ∈ Z, ∀ a, g a x = x)
    (thin : q.observation.ratio p < Fintype.card D)
    (sampling : FiniteAngles p q.observation f) (θ : ℝ) :
    Families ℕ p q.observation θ := by
  have carrier := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace q.core)
  obtain ⟨price,positive,off⟩ := Zeros.off_discs q.system conn (live.mono sub)
  obtain ⟨H,D₀,L,_,ready⟩ := probe_schedule ℕ q.observation hp
    compact live sub forward small moves (fun _ _ => ⟨price,positive,off _⟩)
  obtain ⟨d⟩ := Distortion.analytic q.system compact (sub.trans q.system.sub) forward smooth small
  have prof := q.observation.entropy_profile d live sub p
  have nn : 0 ≤ q.observation.ratio p :=
    div_nonneg (q.observation.projection_bounds p).1
      (q.observation.lyapunov_positive d live sub p).le
  obtain ⟨e⟩ := choose_exponents nn thin
  obtain ⟨W,hW,pay⟩ := e.budgets (rare A)
  obtain ⟨x,hx⟩ := live
  let u : q.core := ⟨x,sub hx⟩
  choose B₀ uniform using d.bands q.observation sub hx standard
  apply ready θ
  intro a ha
  obtain ⟨experiment⟩ := sampling.angular.law (θ := θ) (R := H a) (D₀ := D₀ a)
    (L₀ := L a) (W := W) (x := u) d hx moves carrier conn sub (Subset.refl _) ha e B₀
  exact ⟨((experiment.taylor uniform).packed.angles prof hW (pay _ _)).probes⟩

end CutOverlaps.Components.Realized
