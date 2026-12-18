import MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit
import MultiplicativeConvolutions.DisplacementForcesEntropy
import MultiplicativeConvolutions.DisplacementThresholds

/-! The pointwise original displacement deficit excludes a nearly
deterministic nonzero displacement in any original posterior coupling. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalDisplacementExclusion
open MeasureTheory Filter Set
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.ActualObservationChain
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.OriginalProjectedConditionalGrid
open MultiplicativeConvolutions.ActualConditionalDisplacementDeficit
open MultiplicativeConvolutions.ProjectionGridAmbiguity
open scoped Classical BigOperators ENNReal

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
    [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)


open MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit
open MultiplicativeConvolutions.DisplacementForcesEntropy
open MultiplicativeConvolutions.DisplacementThresholds

theorem joint_pushforward_labels {X Z A D : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace A] [MeasurableSpace D] [MeasurableSingletonClass A] [MeasurableSingletonClass D]
    (Q : Measure X) (Y : X→Z) (hY : Measurable Y) (a : Z→A) (d : Z→D)
    (ha : Measurable a) (hd : Measurable d) :
    joint (Q.map Y) a d=joint Q (a ∘ Y) (d ∘ Y) := by
  funext u v
  unfold joint obsWeight
  rw [Measure.map_apply hY ((ha.prodMk hd) (measurableSet_singleton _))]
  rfl

set_option maxHeartbeats 1800000 in
theorem original_displacement_exclusion
    (hB : ∀ j,diameterBudget P C j≤B) (v : State I)
    (hv : validSlope v) (hDelay : ∀ i,0≤(v i).1) (cal : Flat V)
    (t : ℝ) (N M K T₀ : ℕ) (hN : 1<N)
    (T : J→J→ℝ) (hT : ∀ j,∑ k,|T j k|≤(K:ℝ))
    (ρ : ℝ) (hρ : 0<ρ) (hρ₁ : ρ≤1) (z : J→ℝ) (hZ : ∀ j,|z j|≤(M:ℝ))
    (hzT : matrixRead T z=0) (j : J) (hz : 0 < |z j|) (hT₀ : (3:ℝ)≤(T₀:ℝ)*|z j|)
    (hLoss : Real.log (2*(T₀:ℝ)+1)+Real.log
      ((2*(M+2)+1)^(Fintype.card J)*(2*(K+1)+1)^(Fintype.card J):ℕ)≤(ρ/8)*Real.log N)
    (hInv : (N:ℝ)⁻¹≤ρ/8) :
    let Q := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) cal
    let a := clockGridLabel P C B t v
    let f := clockGridLabel P C B (t+Real.log N) v
    let b := clockGridLabel (projectedObservation P T) C B (t+Real.log N) v
    let y (x : Letters m) (j : J) := Real.exp (t+Real.log N)*obs P C v x j
    conditionalEntropy (joint Q (fun x=>(a x,b x)) f)≤(1-ρ/2)*Real.log N →
    ¬ ∃ π : Measure ((J→ℝ)×(J→ℝ)),IsProbabilityMeasure π ∧
      π.map Prod.fst=Q.map y ∧ π.map Prod.snd=Q.map y ∧
      π.real (badDisplacement z ((N:ℝ)^(-(2:ℤ))))≤(N:ℝ)^(-(2:ℤ)) := by
  intro Q a f b y hHigh hC
  obtain ⟨π,hπ,hF,hS,hBad⟩ := hC
  letI := hπ
  let q := Q.map y
  let u := t+Real.log (N:ℝ)
  let Cw (x : J→ℝ) := (floorWord (radius B t) (fun j=>x j/(N:ℝ)),
    floorWord (radius B u) (matrixRead T x))
  let Fw (x : J→ℝ) := floorWord (radius B u) x
  have hy : Measurable y := measurable_pi_lambda _ fun k=>measurable_const.mul
    (((measurable_pi_apply k).comp (measurable_obs P C)).comp (measurable_const.prodMk measurable_id))
  haveI : IsProbabilityMeasure q := Measure.isProbabilityMeasure_map hy.aemeasurable
  have hA : Measurable Cw := ((measurable_floorWord _).comp
    (measurable_pi_lambda _ fun k=>(measurable_pi_apply k).div_const _)).prodMk
      ((measurable_floorWord _).comp (measurable_matrixRead T))
  have hFw : Measurable Fw := measurable_floorWord _
  have hN' : (1:ℝ)<N := by exact_mod_cast hN
  have hn : (0:ℝ)<N := zero_lt_one.trans hN'
  have hδ : (N:ℝ)^(-(2:ℤ))≤(N:ℝ)⁻¹ := by
    rw [zpow_neg, zpow_ofNat, pow_two, mul_inv]
    exact (mul_le_mul_of_nonneg_left ((inv_le_one₀ hn).mpr hN'.le) (inv_nonneg.mpr hn.le)).trans_eq (mul_one _)
  let loss := Real.log (2*(T₀:ℝ)+1)+Real.log
      ((2*(M+2)+1)^(Fintype.card J)*(2*(K+1)+1)^(Fintype.card J):ℕ)
  let L := Real.log N-loss
  have hLoss0 : 0≤loss := by
    unfold loss
    exact add_nonneg (Real.log_nonneg (by linarith only [show (0:ℝ)≤T₀ from Nat.cast_nonneg _])) (Real.log_natCast_nonneg _)
  have hLog : 0<Real.log (N:ℝ) := Real.log_pos hN'
  have hL : 0≤L := by
    unfold L
    nlinarith only [hLoss,hLog,mul_nonneg (sub_nonneg.mpr hρ₁) hLog.le]
  have hSupp : q {x | ¬∀ j,-(radius B u:ℝ)≤x j ∧ x j≤radius B u}=0 := by
    let S : Set (J→ℝ) := {x | ∀ j,-(radius B u:ℝ)≤x j ∧ x j≤radius B u}
    have hSE : S=(⋂ j,{x : J→ℝ | -(radius B u:ℝ)≤x j ∧ x j≤radius B u}) := by ext x; simp [S]
    have hQ : MeasurableSet {x : J→ℝ | ¬∀ j,-(radius B u:ℝ)≤x j ∧ x j≤radius B u} := by
      change MeasurableSet Sᶜ
      rw [hSE]
      exact (MeasurableSet.iInter fun j=>(measurableSet_le measurable_const (measurable_pi_apply j)).inter
        (measurableSet_le (measurable_pi_apply j) measurable_const)).compl
    unfold q
    rw [Measure.map_apply hy hQ]
    have h0 : y ⁻¹' {x | ¬∀ j,-(radius B u:ℝ)≤x j ∧ x j≤radius B u}=∅ := by
      ext x
      exact iff_false_intro fun h=>h (original_unclipped_label_support P C B hB v hv hDelay u x)
    rw [h0,measure_empty]
  have hLow := displacement_forces_entropy q π hF hS N M K (radius B t) (radius B u) (radius B u) T₀
    (by omega) z ((N:ℝ)^(-(2:ℤ))) L hδ hL hBad hZ j hz hT₀
    (matrixRead T) (measurable_matrixRead T) (transverse_matrix_near_line T K hT z hzT)
    hSupp (by unfold L loss; ring_nf; rfl)
  change (1-(N:ℝ)*(N:ℝ)^(-(2:ℤ)))*L ≤ conditionalEntropy (joint (Q.map y) Cw Fw) at hLow
  rw [joint_pushforward_labels Q y hy Cw Fw hA hFw] at hLow
  have hCw : Cw ∘ y=(fun x=>(a x,b x)) := by
    funext x
    apply Prod.ext
    · change floorWord (radius B t) (fun j=>Real.exp u*obs P C v x j/(N:ℝ)) =
        floorWord (radius B t) (fun j=>Real.exp t*obs P C v x j)
      congr 1
      funext j
      rw [show u=t+Real.log N from rfl,Real.exp_add,Real.exp_log hn]
      field_simp
    · change floorWord (radius B u) (matrixRead T (fun j=>Real.exp u*obs P C v x j)) =
        floorWord (radius B u) (fun j=>Real.exp u*obs (projectedObservation P T) C v x j)
      rw [scaled_obs_comp_projection]
  rw [hCw] at hLow
  have hE : (N:ℝ)*(N:ℝ)^(-(2:ℤ))=(N:ℝ)⁻¹ := by rw [zpow_neg,zpow_ofNat,pow_two,mul_inv,←mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]
  rw [hE] at hLow
  exact no_large_displacement_from_deficit ρ (Real.log N) loss ((N:ℝ)⁻¹) hρ hρ₁ hLog hLoss0 hLoss
    (inv_nonneg.mpr hn.le) hInv _ hLow hHigh

end MultiplicativeConvolutions.OriginalDisplacementExclusion
