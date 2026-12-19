import MultiplicativeConvolutions.OriginalExchangeInformationGrowth
import MultiplicativeConvolutions.CommonPhysicalJumpWindow
import MultiplicativeConvolutions.HaarCalendarTailEvent

/-! Passing from the actual conditional shifted prefix information to
its Haar/calendar mean and choosing the same physical window for all
prefix couplings. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarShiftWindowSelection

open Filter MeasureTheory Set ProbabilityTheory Topology
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualFreshCalendarAverage
open MultiplicativeConvolutions.AveragedOriginalClockEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.HaarStationaryEntropyRate
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.CompactClockStateSpace
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.AveragedClockCoupling
open MultiplicativeConvolutions.RealClockMarkovAverages
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.OriginalClockObservableMeans
open MultiplicativeConvolutions.CalendarInformationBounds
open MultiplicativeConvolutions.CalendarExactInformationMeasurable
open MultiplicativeConvolutions.ActualCalendarInformationComparison
open MultiplicativeConvolutions.HaarExactCalendarInformation
open MultiplicativeConvolutions.PhysicalGridInformationAverage
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.JointClockMeasurability
open MultiplicativeConvolutions.HaarOriginalInformationGap
open MultiplicativeConvolutions.ShiftedActualCalendarInformation
open MultiplicativeConvolutions.HaarShiftedPrefixInformation
open MultiplicativeConvolutions.OriginalHaarUpperEntropyRate
open MultiplicativeConvolutions.CompactFamilyOriginalEntropyLower
open MultiplicativeConvolutions.OriginalEntropyUniformLower
open MultiplicativeConvolutions.ExchangeGrowthFromRates
open scoped Classical ENNReal BigOperators

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {V : I→Type*} {E : I→Set ℝ}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i)) (B : ℕ) (hB : ∀ j,diameterBudget P C j≤B)
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s : ∀ i,Fin (m i)→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
  (hs : ∀ i j,s i j=σ i (g i j)) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hs₀ : ∀ i j,0 < |s i j|)
  (p : ∀ i,Fin (m i)→ℝ) (hp : ∀ i j,0<p i j) (hp1 : ∀ i,∑ j,p i j=1)
  (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j))
  (H : Measure (clockGroup s)) [H.IsAddHaarMeasure]
  {L : ℝ} (hL : ∀ i j,clockDuration (s i) j≤L)
  (b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)



variable (maxLetter : ∀ i,Fin (m i))
  (hMax : ∀ i j,clockDuration (s i) j≤clockDuration (s i) (maxLetter i))


open MultiplicativeConvolutions.OriginalExchangeInformationGrowth
open MultiplicativeConvolutions.CommonPhysicalJumpWindow
open MultiplicativeConvolutions.HaarCalendarTailEvent

omit [∀ i,NeZero (m i)] in
include hB in
theorem integrable_original_physical_shifted_info
    {Z : Type*} [MeasurableSpace Z] (Q : Measure Z) [IsFiniteMeasure Q]
    (F : Z→State I×Flat V) (hF : Measurable F)
    (t r : ℝ) (v : J→ℝ) (hv : ∀ j,|v j|≤1) :
    Integrable (fun x=>physicalShiftedInfo P C B μ g e hδ hE t r v (F x)) Q := by
  let M := wordBudget m δ t+2*Real.log (5^(Fintype.card J):ℕ)
  apply (integrable_const M).mono'
    ((measurable_physicalShiftedInfo P C B μ g e hδ hE t r v).comp hF).aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  let a := physicalShiftedInfo P C B μ g e hδ hE t r v (F x)
  let b₀ := physicalGridInfo P C B μ g e hδ hE t r (F x)
  have hB₀ := physicalGridInfo_band P C B μ g e hδ hE t r (F x)
  have hG := physical_shifted_info_gap P C B hB μ g e hδ hE t r v hv (F x)
  change |a-b₀|≤_ at hG
  change 0≤b₀ ∧ b₀≤_ at hB₀
  change ‖a‖≤M
  rw [Real.norm_eq_abs,show a=(a-b₀)+b₀ by ring]
  exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hB₀.1]; unfold M; linarith only [hB₀.2,hG])

set_option maxHeartbeats 1200000 in
omit [∀ i,NeZero (m i)] in
include hB hδ hD hp hp1 hL in
theorem steady_shifted_info_exact_prod_integral
    (t r : ℝ) (v : J→ℝ) (hv : ∀ j,|v j|≤1) :
    let Q := (normalized s p H).prod (calLaw μ g)
    (∫ x,physicalShiftedInfo P C B μ g e hδ hE t r v (physicalCalendarPair s x) ∂Q)=
      steadyShiftedGridInfo P C B μ g e hδ hE s p H t r v := by
  intro Q
  haveI : IsProbabilityMeasure (normalized s p H) :=
    normalized_probability s p (fun i j=>(hp i j).le) hp1 hδ hD hL H
  haveI : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hI := integrable_original_physical_shifted_info P C B hB μ g e hδ hE Q
    (physicalCalendarPair s) (measurable_physicalCalendarPair s) t r v hv
  rw [integral_prod _ hI]
  rfl

def steadyUniformShiftInfo (k t : ℝ) (q : ℕ) : ℝ :=
  ∑ i : Fin q,steadyShiftedGridInfo P C B μ g e hδ hE s p H k (k+t)
    (fun _=>(i.val:ℝ)/q)

theorem diagonal_shift_abs_le_one (q : ℕ) (i : Fin q) : |(i.val:ℝ)/(q:ℝ)|≤1 := by
  have hq : (0:ℝ)<q := by exact_mod_cast (Nat.zero_le i.val |>.trans_lt i.isLt)
  rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hq.le)]
  exact (div_le_one₀ hq).mpr (by exact_mod_cast i.isLt.le)

set_option maxHeartbeats 1500000 in
include hB hδ hE hde hs hD hs₀ hp hp1 hμ hL hMaps hMax in
theorem original_haar_common_small_shift_window
    (D : Budget (J:=J) C B→ℝ)
    (hLimit : ∀ R,Tendsto (fun n : ℕ=>steadyEntropy R.val C B μ g s p H n/(n:ℝ)) atTop (𝓝 (D R)))
    (hRate : Tendsto (fun r : ℝ=>steadyEntropy P C B μ g s p H r/r) atTop (𝓝 (D ⟨P,hB⟩)))
    (b₀ e₀ c₀ : ℝ) (hb₀ : 0<b₀) (he₀ : 0<e₀) (hc₀ : 0<c₀) (q : ℕ) :
    ∃ T₀>0,∀ T≥T₀,∀ k≥0,∃ t,T≤t-b₀ ∧ t+b₀≤3*T ∧
      c₀*(steadyUniformShiftInfo P C B μ g e hδ hE s p H k (t+b₀) q-
        steadyUniformShiftInfo P C B μ g e hδ hE s p H k (t-b₀) q)≤e₀ := by
  let Info (k : {k : ℝ // 0≤k}) (t : ℝ) := steadyUniformShiftInfo P C B μ g e hδ hE s p H k.val t q
  have hGrow : ∀ ε>0,∃ T₀>0,∀ T≥T₀,∀ x t₁ t₂,T≤t₁→t₁≤t₂→t₂≤3*T→
      Info x t₂-Info x t₁≤ε*T := by
    intro ε hε
    let ε' := ε / ((q:ℝ)+1)
    have hε' : 0<ε' := by unfold ε'; positivity
    obtain ⟨T₀,hT₀,hW⟩ := original_shifted_exchange_window_growth P C B hB μ g e σ hδ hE s hde hs hD hs₀
      p hp hp1 hμ H hL b hMaps maxLetter hMax D hLimit hRate ε' hε'
    refine ⟨T₀,hT₀,fun T hT x t₁ t₂ h₁ h₂ h₃=>?_⟩
    unfold Info steadyUniformShiftInfo
    rw [←Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _i : Fin q,ε'*T := Finset.sum_le_sum fun i _=>
        hW T hT _ (fun _=>diagonal_shift_abs_le_one q i) x.val t₁ t₂ x.property h₁ h₂ h₃
      _ = ((q:ℝ)*ε')*T := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
      _ ≤ ε*T := by
        have hC : ((q:ℝ)*ε')≤ε := by
          unfold ε'
          rw [←mul_div_assoc]
          apply (div_le_iff₀ (by positivity : (0:ℝ)<q+1)).mpr
          nlinarith only [hε]
        exact mul_le_mul_of_nonneg_right hC (hT₀.le.trans hT)
  obtain ⟨T₀,hT₀,hWin⟩ := choose_common_physical_jump_window Info hGrow b₀ e₀ c₀ hb₀ he₀ hc₀
  exact ⟨T₀,hT₀,fun T hT k hk=>hWin T hT ⟨k,hk⟩⟩

end MultiplicativeConvolutions.HaarShiftWindowSelection
