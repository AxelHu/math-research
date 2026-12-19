import MultiplicativeConvolutions.ActualMiddleJumpCoupling
import MultiplicativeConvolutions.HaarCommonJumpWindow

/-! The conditional jump score of the exchanged full prefix integrates to
the original annulus-cover mass, by the actual stationary calendar law. -/
noncomputable section
namespace MultiplicativeConvolutions.StationaryMiddleCover
open MeasureTheory Set
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.ConcatenatedPrefixProduct
open MultiplicativeConvolutions.CalendarMiddleGeometry
open MultiplicativeConvolutions.MiddleJumpGeometry
open MultiplicativeConvolutions.MiddlePrefixExchange
open MultiplicativeConvolutions.RightAssociatedExchange
open MultiplicativeConvolutions.MeasurableMaximalExchange
open MultiplicativeConvolutions.OriginalMiddleMatching
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.TransverseProjectionFamily
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open scoped Classical BigOperators ENNReal

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ} {V : I→Type*}
  [∀ i,NeZero (m i)] [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
  (P : J→I→ℝ) (C : ∀ i,CodingData (E i) (m i))
  (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (g : ∀ i,Fin (m i)→V i)
  (s b : ∀ i,Fin (m i)→ℝ) (e σ : ∀ i,V i→ℝ)
  (hMap : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
  (hs : ∀ i j,s i j=σ i (g i j)) {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)

open MultiplicativeConvolutions.ActualMiddleJumpCoupling
open MultiplicativeConvolutions.CalendarBlockEntropySum
open MultiplicativeConvolutions.HaarCalendarJumpScore
open MultiplicativeConvolutions.HaarCalendarTailEvent
open MultiplicativeConvolutions.SignedClockGroup
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.CompactCalendarBlockConcentration
open MultiplicativeConvolutions.JointCalendarRunMeasurable
open MultiplicativeConvolutions.ClockHaarDensity
open MultiplicativeConvolutions.AveragedOriginalClockEntropy

set_option maxHeartbeats 1400000 in
include hs hMap in
theorem cover_le_of_jump_bound (n t R d M ε : ℝ) (ht : t≤R) (hn : 0≤n) (hd : 0<d)
    (Q : Measure (clockGroup s × Flat V))
    (hC : ∀ᵐ x ∂Q,supportedCalendar μ g x.2)
    (hLaw : Q.map (calendarStep e σ hδ hE t ∘ physicalCalendarPair s)=Q.map (physicalCalendarPair s))
    (hJump : ∀ π : ∀ x : clockGroup s×Flat V, JumpWord e hδ hE s (n+R) x→JumpWord e hδ hE s (n+R) x→ℝ,
        (∀ x w w',0≤π x w w')→
        (∀ x w,(∑ w',π x w w')=stoppedPrefixWeight μ g (jumpCut e hδ hE s (n+R) x) x.2 w)→
        (∀ x w',(∑ w,π x w w')=stoppedPrefixWeight μ g (jumpCut e hδ hE s (n+R) x) x.2 w')→
        Measurable (conditionalJumpProbability P C e hδ hE s (n+R) t d M π)→
        (∫ x,conditionalJumpProbability P C e hδ hE s (n+R) t d M π x ∂Q)≤ε) :
    (∫ x,originalCover P C μ g e hδ hE n (d/Real.exp R) (M/Real.exp R) (physicalCalendarPair s x) ∂Q)≤ε := by
  let F := physicalCalendarPair (V:=V) s
  let G := calendarStep e σ hδ hE t ∘ F
  let Z := originalCover P C μ g e hδ hE n (d/Real.exp R) (M/Real.exp R)
  have hF : Measurable F := measurable_physicalCalendarPair s
  have hG : Measurable G := (joint_calendarStep_measurable e σ hδ hE
    (fun _=>measurable_of_countable _) (fun _=>measurable_of_countable _) t).comp hF
  have hZ : Measurable Z := measurable_originalCover P C μ g e hδ hE n _ _
  choose f hf hScore using fun x : clockGroup s×Flat V=>actual_exchange P C μ g s b e σ hMap hs hδ hE
    t n R d M ht hn hd (embedState x.1.val) x.2
  let p (x : clockGroup s×Flat V) := stoppedPrefixWeight μ g (jumpCut e hδ hE s (n+R) x) x.2
  let π (x : clockGroup s×Flat V) := permCoupling (p x) (f x)
  let S := conditionalJumpProbability P C e hδ hE s (n+R) t d M π
  have hS : S=(fun x=>if supportedCalendar μ g x.2 then Z (G x) else 0) := funext hScore
  have hm : Measurable S := hS ▸ Measurable.ite (measurable_snd (measurableSet_supportedCalendar μ g))
    (hZ.comp hG) measurable_const
  have hB := hJump π (fun x a a'=>by
    dsimp only [π,permCoupling]
    split_ifs <;> first | exact ENNReal.toReal_nonneg | exact le_rfl)
    (fun x=>permCoupling_row (p x) (f x)) (fun x=>permCoupling_column (p x) (f x) (hf x)) hm
  have hAE : S=ᵐ[Q] fun x=>Z (G x) := hC.mono fun x hx=> by simp only [hS,if_pos hx]
  change (∫ x,S x ∂Q)≤ε at hB
  change (∫ x,Z (F x) ∂Q)≤ε
  rw [integral_congr_ae hAE,←integral_map hG.aemeasurable hZ.aestronglyMeasurable,hLaw,
    integral_map hF.aemeasurable hZ.aestronglyMeasurable] at hB
  exact hB

end MultiplicativeConvolutions.StationaryMiddleCover
