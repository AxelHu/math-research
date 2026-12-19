import MultiplicativeConvolutions.OriginalShiftedPrefixChannel
import MultiplicativeConvolutions.JumpChannelOriginalGrids
import MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit

/-! The fixed-state/calendar swap detection inequality on an actual
stopped prefix of the original coding, for any prefix self-coupling. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCalendarJumpInequality
open MeasureTheory Filter Set ProbabilityTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.CalendarGeometryHit
open MultiplicativeConvolutions.ActualFiniteInformationMeasurable
open MultiplicativeConvolutions.ShiftedActualCalendarInformation
open MultiplicativeConvolutions.ActualPrefixChannelLaw
open MultiplicativeConvolutions.WeightedJumpChannel
open MultiplicativeConvolutions.FineDisplacementDetection
open scoped Classical BigOperators ENNReal

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s b : ∀ i,Fin (m i)→ℝ) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))


open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.JumpChannelOriginalGrids
open MultiplicativeConvolutions.QuantitativeJumpBit
open MultiplicativeConvolutions.CoarseShiftInformation
open MultiplicativeConvolutions.DisplacementForcesEntropy

theorem scaled_shifted_grid_band (B : ℕ) (t τ u : ℝ) (hτ : 0≤τ)
    (x y : ℝ) (hx : |x|≤B) (hy : |y|≤B) (ξ : ℝ) (hξ : |ξ|≤1) :
    -(↑(radius B (τ+t+u)+1):ℝ)≤Real.exp u*(Real.exp t*x+Real.exp (τ+t)*y)+ξ ∧
    Real.exp u*(Real.exp t*x+Real.exp (τ+t)*y)+ξ≤(↑(radius B (τ+t+u)+1):ℝ) := by
  have hT : Real.exp t≤Real.exp (τ+t) := Real.exp_le_exp.mpr (by linarith only [hτ])
  have hA := abs_add_le (Real.exp t*x) (Real.exp (τ+t)*y)
  rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos t),abs_of_pos (Real.exp_pos (τ+t))] at hA
  have hX : Real.exp t*|x|≤Real.exp (τ+t)*(B:ℝ) :=
    (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _))
  have hY := mul_le_mul_of_nonneg_left hy (Real.exp_pos (τ+t)).le
  have hA' : |Real.exp t*x+Real.exp (τ+t)*y|≤2*Real.exp (τ+t)*(B:ℝ) := by
    linarith only [hA,hX,hY]
  apply abs_le.mp
  have hB := radius_bound B (τ+t+u)
  have hZ := abs_add_le (Real.exp u*(Real.exp t*x+Real.exp (τ+t)*y)) ξ
  rw [abs_mul,abs_of_pos (Real.exp_pos u)] at hZ
  have hH := mul_le_mul_of_nonneg_left hA' (Real.exp_pos u).le
  rw [show Real.exp u*(2*Real.exp (τ+t)*(B:ℝ))=2*Real.exp (τ+t+u)*(B:ℝ) by rw [Real.exp_add (τ+t) u]; ring] at hH
  push_cast
  linarith only [hB,hZ,hH,hξ]

set_option maxHeartbeats 2200000 in
include hMaps hD hde hs in
theorem original_calendar_jump_inequality (δ₀ : ℝ) (hδ₀ : 0<δ₀) :
    ∃ κ₀ : ℝ,0<κ₀ ∧ ∀ (v : State I) (cal : Flat V) (τ t : ℝ) (q : ℕ),
      ∀ (_hτ : 0≤τ) (_hq : 0<q)
      (_hB : ∀ j,diameterBudget P C j≤B) (_hv : validSlope v) (_hv₀ : ∀ i,0≤(v i).1)
      (_hs₀ : ∀ i j,0 < |s i j|) (_hc : supportedCalendar μ g cal),
      let m₀ := (q:ℝ)^2+1
      let u := Real.log m₀
      let k := calCut e hδ hE τ (fun i=>(v i).1) cal
      let p := stoppedPrefixWeight μ g k cal
      let Q := originalJumpTailLaw P C μ g e σ hδ hE v cal τ t
      let a := translatedPrefixCenter P C v τ t (k:=k)
      ∀ (π : Prefix k (fun i=>Fin (m i))→Prefix k (fun i=>Fin (m i))→ℝ)
      (_hπ : ∀ w w',0≤π w w') (_h₁ : ∀ w,(∑ w',π w w')=p w) (_h₂ : ∀ w',(∑ w,π w w')=p w')
      (L : Finset (Prefix k (fun i=>Fin (m i))× Prefix k (fun i=>Fin (m i)))),
      m₀⁻¹≤δ₀→ (Fintype.card J:ℝ)*Real.log 2≤(q:ℝ)*κ₀/2→
      (∀ ww∈L,∀ j,|a ww.1 j-a ww.2 j|/m₀<1/(q:ℝ))→
      (∀ ww∈L,¬∃ R : Measure ((J→ℝ)×(J→ℝ)),IsProbabilityMeasure R ∧
        R.map Prod.fst=Q ∧ R.map Prod.snd=Q ∧ R.real (badDisplacement (a ww.1-a ww.2) δ₀)≤δ₀)→
      (∑ ww∈L,π ww.1 ww.2)*((q:ℝ)*κ₀/2)≤
        ∑ i : Fin q,
        (shiftedCalInfo P C B μ g e hδ hE τ (τ+t+u) (fun _=>(i.val:ℝ)/q) v cal-
         shiftedCalInfo P C B μ g e hδ hE τ (τ+t-u) (fun _=>(i.val:ℝ)/q) v cal) := by
  obtain ⟨κ₀,hκ₀,hDetect⟩ := actual_jump_channel_bound
    (J:=J) δ₀ hδ₀
  /- The jump constant is obtained before choosing the stopped alphabet. -/
  refine ⟨κ₀,hκ₀,?_⟩
  intro v cal τ t q hτ hq hB hv hv₀ hs₀ hc m₀ u k p Q a π hπ h₁ h₂ L hMδ hκ hNear hNo
  let v₁ := nextCalState e σ hδ hE τ v cal
  let κ : Kernel (Flat V) (Letters m) := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1)
  let Y (x : Letters m) (j : J) := Real.exp t*obs P C v₁ x j
  have hY : Measurable Y := measurable_pi_lambda _ fun j=> measurable_const.mul
    (((measurable_pi_apply j).comp (measurable_obs P C)).comp (measurable_const.prodMk measurable_id))
  haveI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hY.aemeasurable
  obtain ⟨x,hx⟩ := (posterior_support_pointwise μ g cal hc).exists
  have hv₁ : ∀ i,|(v₁ i).2|≤1 := by
    unfold v₁
    rw [←nextCalState_exact g s e σ hde hs hδ hD hE τ v cal x hx]
    exact actual_advance_slope_le_one s hs₀ hδ hD τ v hv _
  have hV (i : I) : |(v i).2|≤1 := by rw [hv i]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hv₀ i))
  have hPos : 0<m₀ := by unfold m₀; positivity
  have hu : Real.exp u=m₀ := Real.exp_log hPos
  let r := radius B (τ+t+u)+1
  let l := radius B (τ+t-u)+1
  have hFin (i : Fin q) (w : Prefix k (fun i=>Fin (m i))) :
    ∀ᵐ x ∂Q,∀ j,-(r:ℝ)≤m₀*(x j+a w j)+(i.val:ℝ)/q ∧
      m₀*(x j+a w j)+(i.val:ℝ)/q≤r := by
    let S : Set (J→ℝ) := {x | ∀ j,-(r:ℝ)≤m₀*(x j+a w j)+(i.val:ℝ)/q ∧
      m₀*(x j+a w j)+(i.val:ℝ)/q≤r}
    have hSm : MeasurableSet S := by
      have hE : S=⋂ j,{x : J→ℝ | -(r:ℝ)≤m₀*(x j+a w j)+(i.val:ℝ)/q ∧
        m₀*(x j+a w j)+(i.val:ℝ)/q≤r} := by ext x; simp [S]
      rw [hE]
      apply MeasurableSet.iInter
      intro j
      have hO : Measurable (fun x : J→ℝ=>m₀*(x j+a w j)+(i.val:ℝ)/q) :=
        (measurable_const.mul ((measurable_pi_apply j).add measurable_const)).add measurable_const
      exact (measurableSet_le measurable_const hO).inter (measurableSet_le hO measurable_const)
    rw [show Q=(κ (rest k cal)).map Y from rfl]
    apply (ae_map_iff hY.aemeasurable hSm).mpr
    apply Eventually.of_forall
    intro x j
    have hR := (readout_bound P C v₁ hv₁ x j).trans (hB j)
    have hZ := (prefix_center_bound P C v hV w j).trans (hB j)
    have hξ : |(i.val:ℝ)/q|≤1 := by
      have hq' : (0:ℝ)<q := by exact_mod_cast hq
      rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hq'.le)]
      exact (div_le_one₀ hq').mpr (by exact_mod_cast i.isLt.le)
    have hBand := scaled_shifted_grid_band B t τ u hτ _ _ hR hZ ((i.val:ℝ)/q) hξ
    exact by simpa only [hu,Y,a,translatedPrefixCenter,r] using hBand
  have hW := hDetect _ Q q r l hq a p π hπ h₁ h₂ L hMδ hκ hFin hNear hNo
  refine hW.trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  have hR := original_shifted_prefix_eq_channel P C B μ g e σ hδ hE s b hD hMaps hde hs τ t u v cal hc
    (fun _=>(i.val:ℝ)/q)
  have hL := original_shifted_prefix_eq_channel P C B μ g e σ hδ hE s b hD hMaps hde hs τ t (-u) v cal hc
    (fun _=>(i.val:ℝ)/q)
  change _ = _ at hR hL
  rw [hu] at hR
  have hCu (w : Prefix k (fun i=>Fin (m i))) :
      shiftedFineLabel l (Real.exp (-u)) (a w) (fun _=>(i.val:ℝ)/q)=coarseBitObservations q l (a w) i := by
    funext x
    unfold shiftedFineLabel coarseBitObservations shiftedCoarseLabel
    rw [Real.exp_neg,hu]
    congr 1
    funext j
    change m₀⁻¹*(x j+a w j)+(i.val:ℝ)/q=(x j+a w j)/m₀+(i.val:ℝ)/q
    simp only [div_eq_mul_inv,mul_comm m₀⁻¹]
  have hW₀ : τ+t+(-u)=τ+t-u := by ring
  -- Re-express the finer and coarser original labels with common tail law.
  refine congrArg₂ (·-·) ?_ ?_
  · simpa only [fineBitObservations,r,m₀] using hR.symm
  · let EqAt (z : ℝ) : Prop := shiftedCalInfo P C B μ g e hδ hE τ z (fun _=>(i.val:ℝ)/q) v cal=
      channelInformation p (fun w=>obsWeight Q
        (shiftedFineLabel (radius B z+1) (Real.exp (-u)) (a w) (fun _=>(i.val:ℝ)/q)))
    change EqAt (τ+t+(-u)) at hL
    rw [hW₀] at hL
    change _=channelInformation p (fun w=>obsWeight Q
        (shiftedFineLabel l (Real.exp (-u)) (a w) (fun _=>(i.val:ℝ)/q))) at hL
    rw [hL]
    simp_rw [hCu]

end MultiplicativeConvolutions.OriginalCalendarJumpInequality
