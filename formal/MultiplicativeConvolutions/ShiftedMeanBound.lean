import MultiplicativeConvolutions.ParametricShiftedClockEntropy

/-! Uniform discrepancy between the original mean grid entropy and its
continuous shift-smoothed approximation. No continuity of the unshifted
floor labels is required. -/
noncomputable section
namespace MultiplicativeConvolutions.ShiftedMeanBound

open Filter MeasureTheory Set ProbabilityTheory
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualGridEntropyComparison
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.ParametricShiftedClockEntropy
open scoped Classical ENNReal BigOperators

theorem integral_abs_diff_le {X : Type*} [MeasurableSpace X] (Q : Measure X)
    [IsProbabilityMeasure Q] (f g : X→ℝ) (hf : Integrable f Q) (hg : Integrable g Q)
    {M : ℝ} (h : ∀ᵐ x ∂Q,|f x-g x|≤M) :
    |(∫ x,f x ∂Q)-(∫ x,g x ∂Q)|≤M := by
  rw [←integral_sub hf hg]
  apply (abs_integral_le_integral_abs).trans
  have hi := integral_mono_ae (hf.sub hg).abs (integrable_const M) h
  simpa only [integral_const,probReal_univ,one_smul] using hi

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (g : ∀ i,Fin (m i)→V i) (ρ : J→Measure ℝ) [∀ j,IsProbabilityMeasure (ρ j)]

def shiftCost (J : Type*) [Fintype J] : ℝ := Real.log (5^(Fintype.card J):ℕ)

theorem mean_shift_error (B : ℕ) (t : ℝ) (q : ReadState I J)
    (hB : ∀ j,diameterBudget q.1 C j≤B) (hc : ∀ i,|(q.2 i).2|≤1)
    (hρ : ∀ᵐ ξ ∂Measure.pi ρ,∀ j,|ξ j|≤1) :
    |smoothedMean C μ g ρ (radius B t+1) t q-averageEntropy q.1 C B μ g t q.2|≤shiftCost J := by
  let K := radius B t
  let L := K+1
  let F := obs q.1 C q.2
  have hF : Measurable F := (measurable_obs q.1 C).comp (measurable_const.prodMk measurable_id)
  have hB₁ (x : Letters m) (j : J) : |Real.exp t*F x j|≤K := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    have h := (readout_bound q.1 C q.2 hc x j).trans (hB j)
    calc
      _ ≤ Real.exp t*(B:ℝ) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ ≤ 2*Real.exp t*(B:ℝ) := by nlinarith [mul_nonneg (Real.exp_pos t).le (show 0≤(B:ℝ) by positivity)]
      _ ≤ _ := radius_bound B t
  have hBounds (x : Letters m) (j : J) (ξ : J→ℝ) (hξ : |ξ j|≤1) :
      -(L:ℝ)≤Real.exp t*F x j+ξ j ∧ Real.exp t*F x j+ξ j≤(L:ℝ) := by
    apply abs_le.mp
    exact (abs_add_le _ _).trans (by dsimp [L]; push_cast; exact add_le_add (hB₁ x j) hξ)
  have hOne (c : Flat V) : |averagedShiftGrid C μ g ρ L t q c-calEntropy q.1 C B μ g t q.2 c|≤shiftCost J := by
    let U := fun ξ=>shiftGridEntropy C μ g L t q c ξ
    let V₀ := fun _ : J→ℝ=>calEntropy q.1 C B μ g t q.2 c
    have hPair : Measurable (fun ξ : J→ℝ=>((q,c),ξ)) := measurable_const.prodMk measurable_id
    have hUI : Integrable U (Measure.pi ρ) := (integrable_const (Real.log (Fintype.card (GridWord J L)))).mono'
      ((measurable_shiftGridEntropy C μ g L t).comp hPair).aestronglyMeasurable
      (Eventually.of_forall fun ξ=>by
        rw [Real.norm_of_nonneg (finite_shiftEntropy_band C μ g L t q c ξ).1]
        exact (finite_shiftEntropy_band C μ g L t q c ξ).2)
    have hx : ∀ᵐ ξ ∂Measure.pi ρ,|U ξ-V₀ ξ|≤shiftCost J := by
      filter_upwards [hρ] with ξ hξ
      have h := grid_shift_entropy_close (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c)
        F hF (Real.exp_pos t) (fun _=>0) ξ K L
        (Eventually.of_forall fun x j=>by simpa only [add_zero] using abs_le.mp (hB₁ x j))
        (Eventually.of_forall fun x j=>hBounds x j ξ (hξ j))
      simpa only [add_zero] using h
    have h := integral_abs_diff_le (Measure.pi ρ) U V₀ hUI (integrable_const _) hx
    simpa [V₀,averagedShiftGrid,U] using h
  let Q := calLaw μ g
  let U := fun c=>averagedShiftGrid C μ g ρ L t q c
  let V₀ := fun c=>calEntropy q.1 C B μ g t q.2 c
  have hUI : Integrable U Q := (integrable_const (Real.log (Fintype.card (GridWord J L)))).mono'
    ((measurable_averagedShiftGrid C μ g ρ L t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun c=>by
      rw [Real.norm_of_nonneg (averagedShiftGrid_band C μ g ρ L t q c).1]
      exact (averagedShiftGrid_band C μ g ρ L t q c).2)
  have hVI : Integrable V₀ Q := integrable_calendar_entropy q.1 C B μ g Q t
    (fun c=>(q.2,c)) (measurable_const.prodMk measurable_id)
  exact integral_abs_diff_le Q U V₀ hUI hVI (Eventually.of_forall hOne)

end MultiplicativeConvolutions.ShiftedMeanBound
