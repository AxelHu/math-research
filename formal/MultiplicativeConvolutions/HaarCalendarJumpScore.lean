import MultiplicativeConvolutions.OriginalCalendarJumpInequality
import MultiplicativeConvolutions.HaarDecodedCalendarTail
import MultiplicativeConvolutions.TransverseProjectionFamily

/-! A coupled stopped-prefix observation has a bounded jump probability;
the actual post-prefix state/letter law agrees with the decoded Haar
tail state used by the uniform displacement theorem. -/
noncomputable section
namespace MultiplicativeConvolutions.HaarCalendarJumpScore
open MeasureTheory Filter Set ProbabilityTheory
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.InvariantCompactClockState
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.CalendarBlockEntropySum
open MultiplicativeConvolutions.HaarCalendarTailEvent
open MultiplicativeConvolutions.HaarDecodedCalendarTail
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.TransverseProjectionFamily
open scoped Classical BigOperators ENNReal

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] [∀ i,NeZero (m i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e σ : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)
  (s : ∀ i,Fin (m i)→ℝ) (hD : ∀ i j,δ≤clockDuration (s i) j)
  (hde : ∀ i j,clockDuration (s i) j=e i (g i j)) (hs : ∀ i j,s i j=σ i (g i j))
  (hs₀ : ∀ i j,0 < |s i j|)

def jumpCut (τ : ℝ) (q : clockGroup s×Flat V) : I→ℕ :=
  calCut e hδ hE τ (fun i=>(embedState q.1.val i).1) q.2

abbrev JumpWord (τ : ℝ) (q : clockGroup s×Flat V) :=
  Prefix (jumpCut e hδ hE s τ q) (fun i=>Fin (m i))

def jumpPairs (τ t d r : ℝ) (q : clockGroup s×Flat V) :
    Finset (JumpWord e hδ hE s τ q×JumpWord e hδ hE s τ q) :=
  let a := translatedPrefixCenter P C (embedState q.1.val) τ t (k:=jumpCut e hδ hE s τ q)
  Finset.univ.filter (fun uv=>a uv.1-a uv.2∈boxAnnulus d r)

def conditionalJumpProbability (τ t d r : ℝ) (π : ∀ q : clockGroup s×Flat V,
    JumpWord e hδ hE s τ q→JumpWord e hδ hE s τ q→ℝ) (q : clockGroup s×Flat V) : ℝ :=
  ∑ uv∈jumpPairs P C e hδ hE s τ t d r q,π q uv.1 uv.2

omit [Fintype J] in
theorem conditionalJumpProbability_band (τ t d r : ℝ) (π : ∀ q : clockGroup s×Flat V,
    JumpWord e hδ hE s τ q→JumpWord e hδ hE s τ q→ℝ) (q : clockGroup s×Flat V)
    (hπ : ∀ w w',0≤π q w w')
    (hL : ∀ w,(∑ w',π q w w')=stoppedPrefixWeight μ g (jumpCut e hδ hE s τ q) q.2 w) :
    0≤conditionalJumpProbability P C e hδ hE s τ t d r π q ∧
    conditionalJumpProbability P C e hδ hE s τ t d r π q≤1 := by
  unfold conditionalJumpProbability
  refine ⟨Finset.sum_nonneg (fun uv _=>hπ _ _),?_⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun uv _ _=>hπ _ _)).trans
  rw [Fintype.sum_prod_type]
  simp_rw [hL]
  unfold stoppedPrefixWeight
  rw [←ENNReal.toReal_sum (fun _ _=>measure_ne_top _ _),sum_measure_singleton,Finset.coe_univ,measure_univ,ENNReal.toReal_one]

def decodedTailPair (τ : ℝ) (q : clockGroup s×Flat V) : clockGroup s×Flat V :=
  decodeCalendarPair s (calendarStep e σ hδ hE τ (physicalCalendarPair s q))

include hD hde hs hs₀ in
omit [∀ i,NeZero (m i)] in
theorem decodedTailPair_actual (τ : ℝ) (q : clockGroup s×Flat V) (hC : supportedCalendar μ g q.2) :
    let v := embedState q.1.val
    let k := jumpCut e hδ hE s τ q
    (embedState (decodedTailPair e σ hδ hE s τ q).1.val,(decodedTailPair e σ hδ hE s τ q).2)=
      (nextCalState e σ hδ hE τ v q.2,rest k q.2) := by
  intro v k
  obtain ⟨x,hx⟩ := (posterior_support_pointwise μ g q.2 hC).exists
  let w : Path m := fun i n=>x (i,n)
  let v' := groupAdvance s hδ hD τ q.1 w
  have hS : embedState v'.val=nextCalState e σ hδ hE τ v q.2 := by
    unfold v'
    rw [embed_groupAdvance s hs₀ hδ hD]
    exact nextCalState_exact g s e σ hde hs hδ hD hE τ v q.2 x hx
  change (embedState (decodeClock s (nextCalState e σ hδ hE τ v q.2)).val,rest k q.2)=_
  rw [←hS,decodeClock_embed]

include hD hde hs hs₀ in
omit [Fintype J] [∀ i,NeZero (m i)] in
theorem actualTailLaw_from_decodedPair (τ t : ℝ) (q : clockGroup s×Flat V)
    (hC : supportedCalendar μ g q.2) :
    let w := decodedTailPair e σ hδ hE s τ q
    originalJumpTailLaw P C μ g e σ hδ hE (embedState q.1.val) q.2 τ t=
      (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) w.2).map
        (fun x j=>Real.exp t*obs P C (embedState w.1.val) x j) := by
  intro w
  have h := decodedTailPair_actual μ g e σ hδ hE s hD hde hs hs₀ τ q hC
  change (embedState w.1.val,w.2)=_ at h
  unfold originalJumpTailLaw jumpCut at *
  dsimp only at h ⊢
  rw [(Prod.mk.inj h).1,(Prod.mk.inj h).2]

end MultiplicativeConvolutions.HaarCalendarJumpScore
