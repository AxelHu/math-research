import MultiplicativeConvolutions.AveragedOriginalClockEntropy
import MultiplicativeConvolutions.ActualGridEntropyComparison

/-! At each fixed depth, the shifted conditional entropy is an actual
continuous function of both the observation matrix and the clock state.
Uniformly bounded shifts have uniformly bounded entropy cost. -/
noncomputable section
set_option maxHeartbeats 3500000
namespace MultiplicativeConvolutions.ParametricShiftedClockEntropy

open Filter MeasureTheory Set ProbabilityTheory Topology
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ConditionalGridEntropy
open MultiplicativeConvolutions.ShiftAveragedEntropyContinuity
open MultiplicativeConvolutions.ActualGridEntropyComparison
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
  {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
  (g : ∀ i,Fin (m i)→V i) (ρ : J→Measure ℝ) [∀ j,IsProbabilityMeasure (ρ j)]

abbrev ReadState (I J : Type*) := (J→I→ℝ)×State I

omit [Fintype J] in
theorem measurable_parametric_read :
    Measurable (fun q : ReadState I J×Letters m=>obs q.1.1 C q.1.2 q.2) := by
  apply measurable_pi_lambda
  intro j
  unfold obs matrixRead
  apply Finset.measurable_sum
  intro i _
  have h1 : Measurable (fun q : ReadState I J×Letters m=>q.1.1 j i) :=
    (measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst.fst)
  have h2 : Measurable (fun q : ReadState I J×Letters m=>centeredObserved C q.1.2 q.2 i) := by
    have hState : Measurable (fun q : ReadState I J×Letters m=>(q.1.2 i).2) :=
      measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst.snd)
    have hPath : Measurable (fun q : ReadState I J×Letters m=>fun j=>q.2 (i,j)) :=
      measurable_pi_lambda _ fun j=>(measurable_pi_apply (i,j)).comp measurable_snd
    exact hState.mul (((C i).code_measurable.comp hPath).sub_const _)
  exact h1.mul h2

omit [Fintype J] in
theorem continuous_parametric_read (x : Letters m) :
    Continuous (fun q : ReadState I J=>obs q.1 C q.2 x) := by
  apply continuous_pi
  intro j
  unfold obs matrixRead
  apply continuous_finset_sum
  intro i _
  apply Continuous.mul
  · exact (continuous_apply i).comp ((continuous_apply j).comp continuous_fst)
  · unfold centeredObserved
    exact (continuous_snd.comp ((continuous_apply i).comp continuous_snd)).mul continuous_const

def shiftLabel (K : ℕ) (t : ℝ) (p : (ReadState I J×(J→ℝ))×Letters m) : GridWord J K :=
  floorWord K (fun j=>Real.exp t*obs p.1.1.1 C p.1.1.2 p.2 j+p.1.2 j)

def shiftGridEntropy (K : ℕ) (t : ℝ) (q : ReadState I J) (c : Flat V) (ξ : J→ℝ) : ℝ :=
  conditionalGridEntropy (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1))
    (shiftLabel C K t) (q,ξ) c

theorem shiftGridEntropy_unfold (K : ℕ) (t : ℝ) (q : ReadState I J) (c : Flat V) (ξ : J→ℝ) :
    shiftGridEntropy C μ g K t q c ξ =
      obsEntropy (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c)
        (fun x=>floorWord K (fun j=>Real.exp t*obs q.1 C q.2 x j+ξ j)) := rfl

def averagedShiftGrid (K : ℕ) (t : ℝ) (q : ReadState I J) (c : Flat V) : ℝ :=
  ∫ ξ,shiftGridEntropy C μ g K t q c ξ ∂Measure.pi ρ

def smoothedMean (K : ℕ) (t : ℝ) (q : ReadState I J) : ℝ :=
  ∫ c,averagedShiftGrid C μ g ρ K t q c ∂calLaw μ g

attribute [local irreducible] productPosterior obsEntropy conditionalGridEntropy shiftGridEntropy

theorem measurable_shiftGridEntropy (K : ℕ) (t : ℝ) :
    Measurable (fun z : (ReadState I J×Flat V)×(J→ℝ)=>shiftGridEntropy C μ g K t z.1.1 z.1.2 z.2) := by
  let Θ := ReadState I J×(J→ℝ)
  let F (p : Θ×Letters m) : J→ℝ := obs p.1.1.1 C p.1.1.2 p.2
  let G (p : Θ×Letters m) : GridWord J K := floorWord K (fun j=>Real.exp t*F p j+p.1.2 j)
  let κ : Kernel (Flat V) (Letters m) := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  have hProj : Measurable (fun p : Θ×Letters m=>(p.1.1,p.2)) := measurable_fst.fst.prodMk measurable_snd
  have hF : Measurable F := (measurable_parametric_read C).comp hProj
  have hGridArg : Measurable (fun p : Θ×Letters m=>fun j=>Real.exp t*F p j+p.1.2 j) := by
    apply measurable_pi_lambda
    intro j
    have h1 : Measurable (fun p : Θ×Letters m=>F p j) := (measurable_pi_apply j).comp hF
    have h2 : Measurable (fun p : Θ×Letters m=>p.1.2 j) := (measurable_pi_apply j).comp measurable_fst.snd
    exact (measurable_const.mul h1).add h2
  have hG : Measurable G := (measurable_floorWord K).comp hGridArg
  have hP : Measurable (fun z : (ReadState I J×Flat V)×(J→ℝ)=>((z.1.1,z.2),z.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  unfold shiftGridEntropy
  exact (measurable_conditionalGridEntropy κ (shiftLabel C K t) hG).comp hP

theorem measurable_averagedShiftGrid (K : ℕ) (t : ℝ) :
    Measurable (fun z : ReadState I J×Flat V=>averagedShiftGrid C μ g ρ K t z.1 z.2) :=
  (measurable_shiftGridEntropy C μ g K t).stronglyMeasurable.integral_prod_right'.measurable

theorem finite_shiftEntropy_band (K : ℕ) (t : ℝ) (q : ReadState I J) (c : Flat V) (ξ : J→ℝ) :
    0≤shiftGridEntropy C μ g K t q c ξ ∧ shiftGridEntropy C μ g K t q c ξ≤Real.log (Fintype.card (GridWord J K)) := by
  let Q : Measure (Letters m) := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c
  let G (x : Letters m) := floorWord K (fun j=>Real.exp t*obs q.1 C q.2 x j+ξ j)
  have hG : Measurable G := (measurable_floorWord K).comp <| measurable_pi_lambda _ fun j=>
    (measurable_const.mul ((measurable_pi_apply j).comp ((measurable_obs q.1 C).comp
      (measurable_const.prodMk measurable_id)))).add measurable_const
  rw [shiftGridEntropy_unfold]
  exact ⟨obsEntropy_nonnegative Q G,obsEntropy_le_log Q G hG⟩

theorem averagedShiftGrid_band (K : ℕ) (t : ℝ) (q : ReadState I J) (c : Flat V) :
    0≤averagedShiftGrid C μ g ρ K t q c ∧
      averagedShiftGrid C μ g ρ K t q c≤Real.log (Fintype.card (GridWord J K)) := by
  let F := fun ξ=>shiftGridEntropy C μ g K t q c ξ
  have hPair : Measurable (fun ξ : J→ℝ=>((q,c),ξ)) := measurable_const.prodMk measurable_id
  have hf : Measurable F := (measurable_shiftGridEntropy C μ g K t).comp hPair
  have hI : Integrable F (Measure.pi ρ) := (integrable_const (Real.log (Fintype.card (GridWord J K)))).mono'
    hf.aestronglyMeasurable (Eventually.of_forall fun ξ=>by
      rw [Real.norm_of_nonneg (finite_shiftEntropy_band C μ g K t q c ξ).1]
      exact (finite_shiftEntropy_band C μ g K t q c ξ).2)
  refine ⟨integral_nonneg fun ξ=>(finite_shiftEntropy_band C μ g K t q c ξ).1,?_⟩
  exact (integral_mono hI (integrable_const _) fun ξ=>(finite_shiftEntropy_band C μ g K t q c ξ).2).trans_eq (by simp)

variable [∀ j,NoAtoms (ρ j)]

theorem continuous_smoothedMean (K : ℕ) (t : ℝ) :
    Continuous (smoothedMean C μ g ρ K t : ReadState I J→ℝ) := by
  rw [continuous_iff_seqContinuous]
  intro q Q hqQ
  let A (z : ReadState I J) (c : Flat V) := averagedShiftGrid C μ g ρ K t z c
  let M := Real.log (Fintype.card (GridWord J K))
  change Tendsto (fun n=>∫ c,A (q n) c ∂calLaw μ g) atTop (𝓝 (∫ c,A Q c ∂calLaw μ g))
  apply tendsto_integral_of_dominated_convergence (fun _=>M)
  · intro n
    exact ((measurable_averagedShiftGrid C μ g ρ K t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact integrable_const M
  · intro n
    exact Eventually.of_forall fun c=>by
      rw [Real.norm_of_nonneg (averagedShiftGrid_band C μ g ρ K t (q n) c).1]
      exact (averagedShiftGrid_band C μ g ρ K t (q n) c).2
  · apply Eventually.of_forall
    intro c
    let N := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c
    let U (z : ReadState I J) (x : Letters m) (j : J) := Real.exp t*obs z.1 C z.2 x j
    have hM (z : ReadState I J) : Measurable (U z) := measurable_pi_lambda _ fun j=>
      measurable_const.mul ((measurable_pi_apply j).comp ((measurable_obs z.1 C).comp
        (measurable_const.prodMk measurable_id)))
    have hlim : ∀ᵐ x ∂N,Tendsto (fun n=>U (q n) x) atTop (𝓝 (U Q x)) := by
      apply Eventually.of_forall
      intro x
      apply tendsto_pi_nhds.mpr
      intro j
      have hJ : Continuous (fun z : ReadState I J=>obs z.1 C z.2 x j) := (continuous_apply j).comp (continuous_parametric_read C x)
      exact tendsto_const_nhds.mul (hJ.continuousAt.tendsto.comp hqQ)
    unfold A averagedShiftGrid
    simp only [shiftGridEntropy_unfold]
    exact shifted_entropy_tendsto N ρ K (fun n=>U (q n)) (U Q) (fun n=>hM (q n)) (hM Q) hlim

end MultiplicativeConvolutions.ParametricShiftedClockEntropy
