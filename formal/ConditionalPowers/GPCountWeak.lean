import ConditionalPowers.GPCountOscillation

/-! Along a convergent tail-length subsequence, the count measures converge
on every Borel set, even one with a large boundary. -/

noncomputable section
set_option maxHeartbeats 930000
namespace ConditionalPowers.GPCountWeak

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw

open GPBranchCount GPCountBudget GPCountRecovery GPCountTransport GPCountOscillation

private theorem split (a b : ℕ → ℝ≥0∞) :
    limsup a atTop + liminf b atTop ≤ limsup (fun n => a n + b n) atTop := by
  rw [limsup_eq_iInf_iSup_of_nat',limsup_eq_iInf_iSup_of_nat',
    liminf_eq_iSup_iInf_of_nat',ENNReal.add_iSup]
  refine iSup_le fun m => le_iInf fun n => ?_
  refine (add_le_add (iInf_le _ (m+n)) le_rfl).trans ?_
  rw [ENNReal.iSup_add]
  refine iSup_le fun j => le_iSup_of_le (j+m) ?_
  have h : (⨅ i, b (i+m)) ≤ b (j+m+n) := by
    rw [show j+m+n = j+n+m by omega]
    exact iInf_le _ (j+n)
  rw [← Nat.add_assoc]
  exact add_le_add le_rfl h

theorem on_sets {v : Circle} (ac : sigma v ≪ volume) {i : ℕ → ℕ}
    (hi : Tendsto i atTop atTop) {L : ℝ≥0∞} (ht : Tendsto (tailLength v ∘ i) atTop (𝓝 L))
    {A : Set ℝ} (ma : MeasurableSet A) :
    Tendsto (fun j => ∫⁻ y in A, budget v (i j) y) atTop (𝓝 (L * sigma v A)) := by
  let B (S : Set ℝ) (j : ℕ) := ∫⁻ y in S, budget v (i j) y
  have lower (S : Set ℝ) (ms : MeasurableSet S) :
      L * sigma v S ≤ liminf (B S) atTop := by
    have h := lower_integral ac hi ht isOpen_univ ms
    simp only [Measure.restrict_univ,whole] at h
    exact h
  have sum : (fun n => B A n + B Aᶜ n) = tailLength v ∘ i := by
    funext j
    exact (lintegral_add_compl _ ma).trans (first_moment v (i j))
  have fin : L ≠ ∞ := ne_top_of_le_ne_top (by norm_num : (25 : ℝ≥0∞) ≠ ∞)
    (le_of_tendsto ht (Eventually.of_forall fun j => N_length (v * spin (i j))))
  refine tendsto_of_le_liminf_of_limsup_le (lower A ma) ?_
  have bound := split (B A) (B Aᶜ)
  rw [sum,ht.limsup_eq] at bound
  apply (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top fin (measure_ne_top (sigma v) (Aᶜ)))).mp
  rw [← mul_add,measure_add_measure_compl ma,measure_univ,mul_one]
  exact (add_le_add le_rfl (lower Aᶜ ma.compl)).trans bound

end ConditionalPowers.GPCountWeak
