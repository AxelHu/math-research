import CutOverlaps.HistoryVarChart
import CutOverlaps.HistorySetsScalar
import CutOverlaps.PairOpenClassification

/-! Distinct-map pressure on an arbitrary plane domain. These
statements use only the raw hypotheses on the original letters.
The measurable structure on the finite alphabet is discrete. -/

noncomputable section
open Set Filter Topology MeasureTheory RealMultipliers
open scoped Classical
namespace CutOverlaps.History.Sets
open Sim

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {f : A → ℂ → ℂ} {Ω : Set ℂ} {o : ℂ}

/-- Use any given real homothety coordinate. The supremum is over
all stationary ergodic laws including laws supported on subalphabets. -/
theorem quotient_data
    (op : IsOpen Ω) (conn : IsConnected Ω)
    (hol : ∀ i, DifferentiableOn ℂ (f i) Ω) (inj : ∀ i, InjOn (f i) Ω)
    (compact : ∀ i, IsCompact (closure (f i '' Ω))) (sub : ∀ i, closure (f i '' Ω) ⊆ Ω)
    (moves : ¬ ∃ p ∈ Ω, ∀ i, f i p = p) (ho : o ∈ Ω)
    {h : ℂ → ℂ} (analytic : AnalyticOnNhd ℂ h Ω) (one : InjOn h Ω)
    (a : A → ℝ) (b : A → ℂ)
    (eq : ∀ i, ∀ z ∈ Ω, h (f i z) = (a i:ℂ) * h z + b i) :
    Variation.Formula Ω (attractor f o) f a b :=
  Variation.chart (core (OpenFamily.of_data op conn hol inj compact sub moves) ho)
    analytic one a b eq

/-- All three geometric cases of the distinct-map theorem.
The scalar pressure is computed at every original word length.
In Case III the entropy rates count actions on the real quotients. -/
theorem distinct_map_pressure
    (op : IsOpen Ω) (conn : IsConnected Ω)
    (hol : ∀ i, DifferentiableOn ℂ (f i) Ω) (inj : ∀ i, InjOn (f i) Ω)
    (compact : ∀ i, IsCompact (closure (f i '' Ω))) (sub : ∀ i, closure (f i '' Ω) ⊆ Ω)
    (moves : ¬ ∃ p ∈ Ω, ∀ i, f i p = p) (ho : o ∈ Ω) :
    let F := OpenFamily.of_data op conn hol inj compact sub moves
    let K := attractor f o
    IsCompact K ∧ K.Infinite ∧ K ⊆ Ω ∧ K = ⋃ i, f i '' K ∧
    (∀ m n, ∀ a ∈ level F m, ∀ b ∈ level F n, EqOn (act a) (act b) K ↔ a = b) ∧
    (∀ s : ℝ, 0 ≤ s →
      Tendsto (fun n : ℕ => DistinctPressure.Pressure.bits (Z K F s n) / n)
        atTop (𝓝 (pressure K F s))) ∧
    (∃! s : ℝ, 0 ≤ s ∧ pressure K F s = 0) ∧
    (¬ AllReal Ω f → Scalar F K 2) ∧
    (InvariantCurve Ω (range f) → Scalar F K 1) ∧
    (FullReal Ω f → ∃ r : RealModel Ω f, affineSpan ℝ (range r.centres) = ⊤ ∧
      Variation.Formula Ω K f r.a (displacement r)) ∧
    (¬AllReal Ω f ∨ InvariantCurve Ω (range f) ∨ FullReal Ω f) ∧
    (InvariantCurve Ω (range f) → AllReal Ω f) ∧
    (FullReal Ω f → AllReal Ω f ∧ ¬InvariantCurve Ω (range f)) := by
  let F := OpenFamily.of_data op conn hol inj compact sub moves
  obtain ⟨closed,inf,inside,fix,equal,lim,root,nr,curve⟩ :=
    scalar_data op conn hol inj compact sub moves ho
  refine ⟨closed,inf,inside,fix,equal,lim,root,nr,curve,?_,F.trichotomy⟩
  rintro ⟨r,span⟩
  exact ⟨r,span,Variation.model (core F ho) r⟩

end CutOverlaps.History.Sets
