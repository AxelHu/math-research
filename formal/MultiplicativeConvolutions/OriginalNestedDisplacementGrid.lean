import MultiplicativeConvolutions.OriginalProjectedConditionalGrid
import MultiplicativeConvolutions.ConditionalNestedIncrement

/-! At integral scale ratio the original clipped labels on the actual
posterior are truly nested on admissible states. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalNestedDisplacementGrid
open MeasureTheory Set Filter
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.StoppedPrefixGridInformation
open MultiplicativeConvolutions.ConditionalNestedIncrement
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.OriginalProjectedConditionalGrid
open scoped Classical ENNReal

variable {X A B : Type*} [MeasurableSpace X]
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  [Fintype A] [Fintype B]

theorem conditional_entropy_nested_ae (Q : Measure X) [IsFiniteMeasure Q]
    (w : X→A) (f : X→B) (hw : Measurable w) (hf : Measurable f)
    (k : B→A) (hk : ∀ᵐ x ∂Q,w x=k (f x)) :
    conditionalEntropy (joint Q w f)=obsEntropy Q f-obsEntropy Q w := by
  have h0 : conditionalEntropy (joint Q f w)=0 := by
    apply conditional_entropy_determined _ (fun _ _=>ENNReal.toReal_nonneg) k
    intro b a h
    change (Q ((fun x=>(f x,w x)) ⁻¹' ({(b,a)}:Set (B×A)))).toReal=0
    have hnull : Q ((fun x=>(f x,w x)) ⁻¹' ({(b,a)}:Set (B×A)))=0 := by
      have hA : ∀ᵐ x ∂Q, x∉(fun x=>(f x,w x)) ⁻¹' ({(b,a)}:Set (B×A)) := by
        filter_upwards [hk] with x hx hMem
        have hPair : (f x,w x)=(b,a) := hMem
        exact h ((Prod.mk.inj hPair).2.symm.trans (hx.trans (congrArg k (Prod.mk.inj hPair).1)))
      simpa only [not_not] using ae_iff.mp hA
    rw [hnull,ENNReal.toReal_zero]
  have h := finiteInformation_symmetric Q w f hw hf
  unfold finiteInformation at h
  rw [h0,sub_zero] at h
  linarith only [h]

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
    [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (R : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)

set_option maxHeartbeats 1000000 in
theorem original_nested_displacement_entropy
    (hB : ∀ j,diameterBudget P C j≤R) (t : ℝ) (M : ℕ) (hM : 0<M)
    (v : State I) (hv : validSlope v) (hDelay : ∀ i,0≤(v i).1) (cal : Flat V) :
    let u := t+Real.log M
    let Q := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal
    conditionalEntropy (joint Q (clockGridLabel P C R t v) (clockGridLabel P C R u v))=
      calEntropy P C R μ g u v cal-calEntropy P C R μ g t v cal := by
  intro u Q
  let k (f : GridWord J (radius R u)) : GridWord J (radius R t) :=
    fun j=>clipCoordinate _ ((f j).val / (M:ℤ))
  apply conditional_entropy_nested_ae Q _ _ (measurable_clockGridLabel P C R t v)
    (measurable_clockGridLabel P C R u v) k
  apply Eventually.of_forall
  intro x
  funext j
  apply Subtype.ext
  have hC (r : ℝ) : ∀ i,-(radius R r:ℝ)≤Real.exp r * obs P C v x i ∧
      Real.exp r*obs P C v x i≤(radius R r:ℝ) := by
    intro i
    have hS (j : I) : |(v j).2|≤1 := by rw [hv j]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hDelay j))
    have hRd := (readout_bound P C v hS x i).trans (hB i)
    have hRd' := mul_le_mul_of_nonneg_left hRd (Real.exp_pos r).le
    have hb := radius_bound R r
    have hPos : 0≤Real.exp r * (R:ℝ) := mul_nonneg (Real.exp_pos r).le (Nat.cast_nonneg _)
    exact abs_le.mp (by
      rw [abs_mul,abs_of_pos (Real.exp_pos r)]
      linarith only [hRd',hb,hPos])
  have hCoarse := clipped_grid_matches (radius R t) (fun i=>Real.exp t*obs P C v x i) (hC t) j
  have hFine := clipped_grid_matches (radius R u) (fun i=>Real.exp u*obs P C v x i) (hC u) j
  change (floorWord _ _ j).val=(clipCoordinate _ (((floorWord _ _) j).val / (M:ℤ))).val
  rw [hFine,←Int.floor_div_natCast]
  have hScale : (Real.exp u*obs P C v x j)/(M:ℝ)=Real.exp t*obs P C v x j := by
    have hM' : (0:ℝ)<M := by exact_mod_cast hM
    rw [show u=t+Real.log M from rfl,Real.exp_add, Real.exp_log hM']
    field_simp
  rw [hScale]
  rfl

end MultiplicativeConvolutions.OriginalNestedDisplacementGrid
