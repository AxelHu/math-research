import MultiplicativeConvolutions.RepresentativeDiscard
import MultiplicativeConvolutions.ActualBoundedFinalStates

/-! Actual stopped physical states on original addresses, even with
overlaps, cost only a polynomial in the log scale when discarding
uniformly exceptional annular Fourier events. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalStateDiscard
open Set MeasureTheory
open MultiplicativeConvolutions.RepresentativeDiscard
open MultiplicativeConvolutions.ActualBoundedFinalStates
open MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.TrueCylinderGeometry
open MultiplicativeConvolutions.OriginalLocalCylinderPartition
open MultiplicativeConvolutions.RootClockCylinders
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped Classical ENNReal
variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {m : I→ℕ} {E : I→Set ℝ}
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (s : ∀ i,Fin (m i)→ℝ)

theorem original_discard (hs : ∀ i j,0<abs (s i j)) (hp : ∀ i j,0<μ i {j})
    {a W : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j) (hW₀ : 0≤W) (hW : ∀ i j,clockDuration (s i) j≤W)
    (t₀ : ℝ) (x₀ : Path m) (t : ℝ) (ht : 0≤t) (Q : Measure Ω) [SFinite Q]
    (bad : State I→Set ((I→ℝ)×Ω)) (hm : ∀ c,valid W c→MeasurableSet (bad c)) (ε : ℝ≥0∞)
    (hbad : ∀ c,valid W c→((sourceLaw C μ).prod Q) (bad c)≤ε) :
    let P := pathLaw μ
    let A := {x | key s ha hA t₀ x=key s ha hA t₀ x₀}
    ((condition P A).prod Q) {z | (point C z.1,z.2)∈bad (advance s ha hA t (origin I) z.1)}≤
      (P A)⁻¹*(((⌈t/a⌉₊+1)^(∑ i,m i):ℕ):ℝ≥0∞)*ε := by
  intro P A
  haveI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i=>law (μ i))))
  have hp₀ : P A≠0 := (cell_positive μ s ha hA hp t₀ x₀).ne'
  let T := allowed s t a W
  have h₁ := address_state_bad P A hp₀ (point C) (point_continuous C).measurable Q T
    (fun z=>advance s ha hA t (origin I) z.1) (fun z=>actual_allowed s hs ha hA hW₀ hW t ht z.1) bad
    (fun c hc=>hm c (allowed_valid s t a W hc)) ε (fun c hc=>by
      change (((pathLaw μ).map (point C)).prod Q) (bad c)≤_
      rw [point_law];exact hbad c (allowed_valid s t a W hc))
  refine h₁.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr (allowed_card s t a W)) ε) _
end MultiplicativeConvolutions.OriginalStateDiscard
