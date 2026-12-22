import CutOverlaps.StepComplex
import CutOverlaps.PairAxisResult
import CutOverlaps.PairOpenClassification
import CutOverlaps.PairQuotientSource

/-! The stationary dimension theorem for a finite family of
holomorphic injections. The alternatives use the original domain,
which can be unbounded or multiply connected. The quotient conclusion
is available in every prescribed real homothety coordinate. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts RealMultipliers
namespace CutOverlaps.Domain
open History History.Sim

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {Ω : Set ℂ} {φ : A → ℂ → ℂ}

theorem stationary (op : IsOpen Ω) (conn : IsConnected Ω)
    (hol : ∀ i, DifferentiableOn ℂ (φ i) Ω) (inj : ∀ i, InjOn (φ i) Ω)
    (compact : ∀ i, IsCompact (closure (φ i '' Ω))) (sub : ∀ i, closure (φ i '' Ω) ⊆ Ω)
    (moves : ¬ ∃ z ∈ Ω, ∀ i, φ i z = z)
    (p : Process A) (hp : p.Positive) :
    ((¬ AllReal Ω φ ∧ SourceConclusion Ω φ p 2) ∨
      (InvariantCurve Ω (range φ) ∧ SourceConclusion Ω φ p 1) ∨
      ∃ r : RealModel Ω φ, affineSpan ℝ (range r.centres) = ⊤ ∧
        QuotientConclusion Ω φ r.a (displacement r) p) ∧
    (InvariantCurve Ω (range φ) → AllReal Ω φ) ∧
    (FullReal Ω φ → AllReal Ω φ ∧ ¬ InvariantCurve Ω (range φ)) ∧
    ∀ (h : ℂ → ℂ), AnalyticOnNhd ℂ h Ω → InjOn h Ω → ∀ (a : A → ℝ) (b : A → ℂ),
      (∀ i, ∀ z ∈ Ω, h (φ i z) = (a i:ℂ)*h z + b i) →
        QuotientConclusion Ω φ a b p := by
  have F := OpenFamily.of_data op conn hol inj compact sub moves
  obtain ⟨cases,curve,full⟩ := F.trichotomy
  refine ⟨?_,curve,full,fun h hh hi a b eq => chart_formula F hh hi a b eq p hp⟩
  rcases cases with nr|axis|⟨r,span⟩
  · exact Or.inl ⟨nr,nonreal_plane F nr p hp⟩
  · exact Or.inr (Or.inl ⟨axis,Curve.source F axis p hp⟩)
  exact Or.inr (Or.inr ⟨r,span,model_formula F r p hp⟩)

end CutOverlaps.Domain
