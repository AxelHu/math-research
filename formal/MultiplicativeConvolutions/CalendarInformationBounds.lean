import MultiplicativeConvolutions.ActualCalendarInformationAdditivity
import MultiplicativeConvolutions.FiniteExactEntropyAgreement

/-! Uniform-in-calendar bounds for the information carried by a
stopped prefix: its finite alphabet is bounded by the original
number of visible letters, independently of resolution of readout. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarInformationBounds

open MeasureTheory Set Filter
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ExactObservationEntropy
open MultiplicativeConvolutions.FiniteExactEntropyAgreement
open MultiplicativeConvolutions.ActualCalendarInformationAdditivity
open MultiplicativeConvolutions.IndependentCalendarPosterior
open scoped Classical BigOperators

variable {X A : Type*} [mx : MeasurableSpace X] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
  (Q : Measure X) [IsProbabilityMeasure Q]

theorem labelEntropy_nonneg {M : MeasurableSpace X} (hM : M ≤ mx) (W : X→A) (hW : Measurable[mx] W) :
    0≤labelEntropy (mX:=mx) Q M W := by
  letI : MeasurableSpace X := mx
  unfold labelEntropy
  apply Finset.sum_nonneg
  intro a _
  apply integral_nonneg_of_ae
  exact (probGiven_mem (mX:=mx) Q hM W hW a).mono (fun _ h=>Real.negMulLog_nonneg h.1 h.2)

theorem labelInformation_le_log {M : MeasurableSpace X} (hM : M ≤ mx) (W : X→A) (hW : Measurable[mx] W) :
    labelInformation (mX:=mx) Q M W ≤ Real.log (Fintype.card A) := by
  letI : MeasurableSpace X := mx
  unfold labelInformation
  rw [labelEntropy_bot_eq_obsEntropy Q W hW]
  exact (sub_le_self _ (labelEntropy_nonneg Q hM W hW)).trans (obsEntropy_le_log Q W hW)

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {V : I→Type*} {E : I→Set ℝ}
  [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (e : ∀ i,V i→ℝ) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i l,δ≤e i l)

def cutCap (δ t : ℝ) : ℕ := ⌈t/δ⌉₊

def wordBudget (m : I→ℕ) (δ t : ℝ) : ℝ :=
  Real.log (Fintype.card (Prefix (fun _ : I=>cutCap δ t) (fun i=>Option (Fin (m i)))))

omit [Fintype I] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)] in
theorem calCut_le_cap (t : ℝ) (c₀ : State I) (c : Flat V) (hc : ∀ i,0≤(c₀ i).1) (i : I) :
    calCut e hδ hE t (fun j=>(c₀ j).1) c i≤cutCap δ t := by
  apply firstCut_bound
  exact (sub_le_self _ (hc i)).trans ((div_le_iff₀ hδ).mp (Nat.le_ceil _))

omit [Fintype I] in
def padWord (K : ℕ) (n : I→ℕ) (w : Prefix n (fun i=>Fin (m i))) :
    Prefix (fun _ : I=>K) (fun i=>Option (Fin (m i))) :=
  fun p=>if h : p.2.val<n p.1 then some (w ⟨p.1,⟨p.2.val,h⟩⟩) else none

omit [Fintype I] in
theorem padWord_injective (K : ℕ) (n : I→ℕ) (hn : ∀ i,n i≤K) :
    Function.Injective (padWord (m:=m) K n) := by
  intro a b h
  funext q
  have h' := congrFun h ⟨q.1,⟨q.2.val,q.2.isLt.trans_le (hn q.1)⟩⟩
  simpa only [padWord,dif_pos q.2.isLt,Option.some.injEq] using h'

set_option maxHeartbeats 950000 in
omit [Fintype J] in
theorem calExactInfo_band (t : ℝ) (c₀ : State I) (c : Flat V) (hc : ∀ i,0≤(c₀ i).1) :
    0≤calExactInfo P C μ g e hδ hE t c₀ c ∧
      calExactInfo P C μ g e hδ hE t c₀ c≤wordBudget m δ t := by
  let κ := productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c
  let F := obs P C c₀
  let k := calCut e hδ hE t (fun j=>(c₀ j).1) c
  have hF : Measurable F := (measurable_obs P C).comp (measurable_const.prodMk measurable_id)
  change 0≤labelInformation κ (MeasurableSpace.comap F inferInstance) (pre (X:=fun i=>Fin (m i)) k) ∧
    labelInformation κ (MeasurableSpace.comap F inferInstance) (pre (X:=fun i=>Fin (m i)) k)≤wordBudget m δ t
  have hn := labelInformation_nonneg κ hF.comap_le (pre (X:=fun i=>Fin (m i)) k) (measurable_pre (X:=fun i=>Fin (m i)) k)
  have hl := labelInformation_le_log κ hF.comap_le (pre (X:=fun i=>Fin (m i)) k) (measurable_pre (X:=fun i=>Fin (m i)) k)
  have hCard := Fintype.card_le_of_injective (padWord (m:=m) (cutCap δ t) k)
    (padWord_injective (cutCap δ t) k (calCut_le_cap e hδ hE t c₀ c hc))
  have hPos : 0<Fintype.card (Prefix k (fun i=>Fin (m i))) := by
    letI : Nonempty (Letters m) := nonempty_of_isProbabilityMeasure κ
    exact Fintype.card_pos_iff.mpr (Nonempty.map (pre (X:=fun i=>Fin (m i)) k) inferInstance)
  exact ⟨hn,hl.trans (Real.log_le_log (by exact_mod_cast hPos) (by exact_mod_cast hCard))⟩

end MultiplicativeConvolutions.CalendarInformationBounds
