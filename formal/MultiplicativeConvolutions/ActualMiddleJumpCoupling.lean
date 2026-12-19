import MultiplicativeConvolutions.MatchedMiddleJumpScore
import MultiplicativeConvolutions.FirstCutComposition

/-! Lift the middle-word exchange to the actual stopped cut, including
calendars of zero prior mass. The diagonal coupling there makes the
conditional score a measurable supported indicator. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualMiddleJumpCoupling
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

open MultiplicativeConvolutions.MatchedMiddleJumpScore
open MultiplicativeConvolutions.FirstCutComposition
open MultiplicativeConvolutions.CalendarBlockEntropySum
open MultiplicativeConvolutions.HaarCalendarJumpScore
open MultiplicativeConvolutions.HaarCalendarTailEvent
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.JointCalendarRunMeasurable

set_option maxHeartbeats 1000000 in
include hMap hs in
omit [Fintype J] in
theorem actual_exchange (t n R d M : ℝ) (ht : t≤R) (hn : 0≤n) (hd : 0<d)
    (v : State I) (cal : Flat V) :
    let k₀ := calCut e hδ hE (n+R) (fun i=>(v i).1) cal
    let A := translatedPrefixCenter P C v (n+R) t (k:=k₀)
    let p := stoppedPrefixWeight μ g k₀ cal
    ∃ f : Equiv.Perm (Prefix k₀ (fun i=>Fin (m i))),
      (∀ x,p (f x)=p x) ∧
      (∑ uv∈Finset.univ.filter (fun uv : Prefix k₀ (fun i=>Fin (m i)) × Prefix k₀ (fun i=>Fin (m i))=>A uv.1-A uv.2∈boxAnnulus d M),
        permCoupling p f uv.1 uv.2)=
      if supportedCalendar μ g cal then originalCover P C μ g e hδ hE n
        (d/Real.exp R) (M/Real.exp R) (calendarStep e σ hδ hE t (v,cal)) else 0 := by
  intro k₀ A p
  by_cases hc : supportedCalendar μ g cal
  · rw [if_pos hc]
    let k := calCut e hδ hE t (fun i=>(v i).1) cal
    let v₁ := nextCalState e σ hδ hE t v cal
    let cal₁ := rest k cal
    let l := calCut e hδ hE n (fun i=>(v₁ i).1) cal₁
    let v₂ := nextCalState e σ hδ hE n v₁ cal₁
    let r := calCut e hδ hE (R-t) (fun i=>(v₂ i).1) (rest l cal₁)
    have hCut : k₀=fun i=>k i+(l i+r i) := by
      funext i
      change calCut e hδ hE (n+R) _ cal i=_
      have h₁ := calCut_add e σ hδ hE t (n+(R-t)) (by linarith) v cal i
      rw [show t+(n+(R-t))=n+R by ring] at h₁
      exact h₁.trans (congrArg (k i+·) (calCut_add e σ hδ hE n (R-t) (by linarith) v₁ cal₁ i))
    let T (K : I→ℕ) : Prop :=
      let B := translatedPrefixCenter P C v (n+R) t (k:=K)
      let w := stoppedPrefixWeight μ g K cal
      ∃ f : Equiv.Perm (Prefix K (fun i=>Fin (m i))), (∀ a,w (f a)=w a) ∧
        (∑ uv∈Finset.univ.filter (fun uv : Prefix K (fun i=>Fin (m i)) × Prefix K (fun i=>Fin (m i))=>
          B uv.1-B uv.2∈boxAnnulus d M),permCoupling w f uv.1 uv.2)=
          originalCover P C μ g e hδ hE n (d/Real.exp R) (M/Real.exp R) (calendarStep e σ hδ hE t (v,cal))
    change T k₀
    rw [hCut]
    let f := matchedPermutation P C μ g n (d/Real.exp R) (M/Real.exp R) l v₁ cal₁
    refine ⟨rightMiddlePermutation k l r f,rightMiddlePermutation_preserves μ g k l r cal f
      (matchedPermutation_weight P C μ g n _ _ l v₁ cal₁),?_⟩
    exact matched_long_score P C μ g s b e σ hMap hs hδ hE t n R d M hd v cal hc r
  · refine ⟨Equiv.refl _,fun _=>rfl,?_⟩
    rw [if_neg hc,permCoupling_score p (Equiv.refl _) (fun x y=>A x-A y∈boxAnnulus d M)]
    simp [zero_not_annulus d M hd]

end MultiplicativeConvolutions.ActualMiddleJumpCoupling
