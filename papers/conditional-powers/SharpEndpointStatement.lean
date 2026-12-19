import ConditionalPowers.SharpExactExamples
import ConditionalPowers.SharpStarSingular

/-! One scalar direction serves all integer projection and star examples. -/

noncomputable section
namespace ConditionalPowers.SharpEndpointStatement
open Set MeasureTheory Filter Topology
open scoped ENNReal
open OriginalSharpModel OriginalSharpProductSource OriginalSharpPlaneObstruction
  OriginalGlobalSchubert OriginalSharpGP SharpExceptionEquality SharpLocalClock
  SharpExactExamples SharpScalePassage FibreMeasure

def Readout (v : Circle) : Prop :=
  (∀ a c d : ℕ,
    let B := carrier a c d (N v)
    let ρ := law a c d (sigma v)
    let D := variety (a+1) (cubeSpan a c d) a
    IsCompact B ∧ IsProbabilityMeasure ρ ∧ (∀ᵐ x ∂ρ, x ∈ B) ∧
    exactLocal ρ (a+c+1 : ℕ) ∧ dimH B = ((a+c+1 : ℕ) : ℝ≥0∞) ∧
    dimH D = (((a+1)*(c+d)-c : ℕ) : ℝ≥0∞) ∧
    planes (a+1) (fun K => NullImage K B) = D ∧
    planes (a+1) (fun K => Singular K ρ) = D ∧
    planes (a+1) (fun K => Perpendicular K ρ) = D) ∧
  (∀ a : ℕ,
    let K := OriginalSharpStar.set a (N v)
    let ρ := OriginalSharpStar.m a (sigma v)
    IsCompact K ∧ (∀ᵐ x ∂ρ, x ∈ K) ∧ exactLocal ρ (a+1 : ℕ) ∧
    dimH K = ((a+1 : ℕ) : ℝ≥0∞) ∧ volume K = 0 ∧ SharpStarSingular.Failure K ρ)

theorem both (v : Circle) (one : OneDirection v) : Readout v := by
  obtain ⟨cp,car⟩ := SharpLocalClock.carried v
  constructor
  · intro a c d
    obtain ⟨hc,prob,full,ed,dim,_⟩ :=
      OriginalSharpInteger.from_scalar a c d _ _ cp car one.1 (scalar v one)
    exact ⟨hc,prob,full,ed,dim,exact_locus a c d _ _ car one.1⟩
  · intro a
    obtain ⟨hc,full,ed,dim,z,h,_⟩ := SharpStarSingular.endpoint v one a
    exact ⟨hc,full,ed,dim,z,h⟩

theorem via_budgets (v : Circle) (nul : volume (N v) = 0)
    (δ : ℕ → ℝ) (lim : Tendsto δ atTop (𝓝 0))
    (budget : ∀ j, ∃ r : ℕ → ℝ, Scales r ∧
      (∑' n, sigma v {z | ¬ Test v (δ j) z (r n)}) ≠ ∞) : Readout v :=
  both v (from_budgets v nul δ lim budget)

theorem via_clock {ι : Type*} (h : OriginalSharpPaper.ClockData ι) :
    ∃ v : Circle, Readout v := by
  obtain ⟨v,hv⟩ := from_clock h
  exact ⟨v,both v hv⟩

#print axioms ConditionalPowers.SharpExactExamples.noninteger
#print axioms ConditionalPowers.SharpExactExamples.projection
#print axioms both
#print axioms via_budgets
#print axioms via_clock
end ConditionalPowers.SharpEndpointStatement
