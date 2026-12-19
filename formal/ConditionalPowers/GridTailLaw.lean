import ConditionalPowers.DimensionSourceCap
import ConditionalPowers.ActualPastLaw

noncomputable section
namespace ConditionalPowers.GridJump
open MeasureTheory Real Set Filter Topology
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct RealStopGeometry
  NormalizedWordOperator EntropyObservations EntropyLower MeasureLabelEntropy BlockGridGeometry
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (p : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (p i)]

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
theorem horizon (d : ∀ i, A i → ℝ) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ i a, δ ≤ d i a)
    (t : ℝ) : ∃ N : I → ℕ, ∀ i x, log (exp t) ≤ elapsed (d i) x (N i) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (t/δ)
  refine ⟨fun _ => n,fun i x => ?_⟩
  rw [log_exp]
  exact ((div_le_iff₀ hδ).mp hn).trans (elapsed_lower (d i) x n δ (hd i))

/-- This identifies the whole conditional distribution of the tail.
Zeros off the range of the actual stopping map require no choices. -/
theorem tails (d : ∀ i, A i → ℝ) (s : I → ℝ) (N : I → ℕ)
    (hN : ∀ i x, s i ≤ elapsed (d i) x (N i)) (pad : ∀ i, A i) :
    let μ := addressLaw p
    let W := read d s N hN pad
    ∀ w, μ (W ⁻¹' {w}) ≠ 0 →
      (ProbabilityTheory.cond μ (W ⁻¹' {w})).map
        (ActualPastLaw.tail (fun i => (w i).1.val)) = μ := by
  intro μ W w hw
  have hn : (W ⁻¹' {w}).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,measure_empty] at hw
    exact hw rfl
  obtain ⟨z,hz⟩ := hn
  change W z = w at hz
  subst w
  haveI := ProbabilityTheory.cond_isProbabilityMeasure hw
  apply Measure.ext
  intro E hE
  rw [Measure.map_apply (ActualPastLaw.measurable_tail _) hE]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (ActualPastLaw.conditional p d s N hN pad z
      (ENNReal.toReal_pos hw (measure_ne_top _ _)) E hE)

theorem realize {Y : Type*} [MeasurableSpace Y] {W : Type*} (μ : Measure Y)
    (w : Y → W) (i : W) (h : labelProbability μ w i ≠ 0) : ∃ z, i = w z := by
  have hn : (w ⁻¹' {i}).Nonempty := by
    by_contra he
    exact h (by rw [labelProbability,not_nonempty_iff_eq_empty.mp he,measureReal_empty])
  obtain ⟨z,hz⟩ := hn
  exact ⟨z,(show w z = i from hz).symm⟩

end ConditionalPowers.GridJump
