import CutOverlaps

/-!
# Dimensions of attractors, with no given source

These checks use the original generator families. For the plane the discrete
measurable structure on the finite alphabet is used only to state the
variational formula. It does not prescribe probabilities on the letters.
-/

noncomputable section
open Set Filter Topology MeasureTheory RealMultipliers
open CutOverlaps CutOverlaps.History CutOverlaps.History.Sets
open DistinctPressure DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open DistinctPressure.Pressure.Covers
open scoped Classical

namespace AttractorCheck

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Both the system of distinct maps and the invariant set are constructed
from the family. Derivative norms in this formula are taken on [0,1]. -/
theorem interval (f : A → ℝ → ℝ) (σ ρ : ℝ)
    (an : ∀ i, AnalyticOnNhd ℝ (f i) unitInterval)
    (maps : ∀ i, MapsTo (f i) unitInterval unitInterval)
    (lo : 0 < σ) (hi : ρ < 1)
    (bound : ∀ i, ∀ x ∈ unitInterval, σ ≤ |deriv (f i) x| ∧ |deriv (f i) x| ≤ ρ)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, f i x = x) :
    let G := IntervalCase.generators an maps lo hi bound
    (∃! K, IntervalCase.InvariantSet G K) ∧
      ∀ K, IntervalCase.InvariantSet G K →
        ∃! s : ℝ, 0 ≤ s ∧
          Tendsto (fun n : ℕ =>
            DistinctPressure.Pressure.bits
              (∑ g ∈ G.family.system.maps n, derivativeNorm g ^ s) / n) atTop (𝓝 0) ∧
          let L := (Subtype.val : unitInterval → ℝ) '' K
          let d := ENNReal.ofReal (min 1 s)
          (dimH L = d ∧ packing L = d ∧ lowerBox L = d ∧ upperBox L = d) ∧
            Tendsto (quotient L) (𝓝[>] 0) (𝓝 (min 1 s)) := by
  obtain ⟨ex,formula⟩ := IntervalCase.interval an maps lo hi bound moves
  exact ⟨ex,fun K inv => (formula K inv).1⟩

variable [MeasurableSpace A] [MeasurableSingletonClass A] {Ω : Set ℂ} {f : A → ℂ → ℂ}

def Variational (K : Set ℂ) (a : A → ℝ) (b : A → ℂ) : Prop :=
  let S (p : Variation.Law A) (V : Submodule ℝ ℂ) :=
    (Module.finrank ℝ V : ℝ) +
      p.rate (Sim.onQuotient a b V) / (∫ w, -Real.log |a (w 0)| / Real.log 2 ∂p.μ)
  ∃ d : ℝ, 0 ≤ d ∧ Result K d ∧
    IsLUB {x | ∃ p : Variation.Law A, Ergodic (MobiusOverlaps.Cuts.shift 1) p.μ ∧
      IsLeast (range (S p)) x} d

/-- The tests on periodic multipliers and invariant curves apply to the
original maps. Pressure and entropy use all lengths, with one term per
distinct action. Every admissible real homothety chart can be used. -/
theorem plane (op : IsOpen Ω) (conn : IsConnected Ω)
    (hol : ∀ i, DifferentiableOn ℂ (f i) Ω) (inj : ∀ i, InjOn (f i) Ω)
    (compact : ∀ i, IsCompact (closure (f i '' Ω))) (sub : ∀ i, closure (f i '' Ω) ⊆ Ω)
    (moves : ¬ ∃ p ∈ Ω, ∀ i, f i p = p) (o : ℂ) (ho : o ∈ Ω) :
    let F := OpenFamily.of_data op conn hol inj compact sub moves
    let K := attractor f o
    (∀ s : ℝ, 0 ≤ s →
      Tendsto (fun n : ℕ => DistinctPressure.Pressure.bits
        (∑ X ∈ level F n, (sSup ((fun z => ‖deriv (act X) z‖) '' K)) ^ s) / n)
        atTop (𝓝 (History.Sets.pressure K F s))) ∧
    (∃! s : ℝ, 0 ≤ s ∧ History.Sets.pressure K F s = 0) ∧
    ((¬AllReal Ω f ∧ Scalar F K 2) ∨
      (InvariantCurve Ω (range f) ∧ Scalar F K 1) ∨
      ∃ r : RealModel Ω f, affineSpan ℝ (range r.centres) = ⊤ ∧
        Variational K r.a (Sim.displacement r)) ∧
    ∀ h : ℂ → ℂ, AnalyticOnNhd ℂ h Ω → InjOn h Ω → ∀ (a : A → ℝ) (b : A → ℂ),
      (∀ i, ∀ z ∈ Ω, h (f i z) = (a i:ℂ) * h z + b i) → Variational K a b := by
  obtain ⟨_,_,_,_,_,lim,root,nr,curve,real,cases,_,_⟩ :=
    distinct_map_pressure op conn hol inj compact sub moves ho
  refine ⟨lim,root,?_,fun _ an one a b eq =>
    (quotient_data op conn hol inj compact sub moves ho an one a b eq).2.2⟩
  rcases cases with hn|hc|hr
  · exact .inl ⟨hn,nr hn⟩
  · exact .inr (.inl ⟨hc,curve hc⟩)
  obtain ⟨r,span,form⟩ := real hr
  exact .inr (.inr ⟨r,span,form.2.2⟩)

#print axioms interval
#print axioms plane
#check Seven.seven
#print axioms Seven.seven

end AttractorCheck
