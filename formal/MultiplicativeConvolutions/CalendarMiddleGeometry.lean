import MultiplicativeConvolutions.ConcatenatedPrefixProduct
import MultiplicativeConvolutions.BlockedAffineCoding
import MultiplicativeConvolutions.ActualAffineCalendarCoding

/-! Positive mass means every stopped letter realizes its given label.
The signed contraction is therefore unchanged by exchanging a middle
word in the same calendar. Both outside blocks cancel exactly. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarMiddleGeometry
open MeasureTheory Set
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.CodedCylinderDiameters
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.DependentCalendarActualCut
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.PathwiseCalendarEntropyBlock
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open MultiplicativeConvolutions.OriginalShiftedPrefixChannel
open MultiplicativeConvolutions.ConcatenatedPrefixProduct
open scoped Classical BigOperators ENNReal

variable {I : Type*} {m : I→ℕ} {E : I→Set ℝ}

def prefixMatches {V : I→Type*} (g : ∀ i,Fin (m i)→V i) {k : I→ℕ}
    (cal : Flat V) (w : Prefix k (fun i=>Fin (m i))) : Prop :=
  ∀ p : Σ i,Fin (k i),g p.1 (w p)=cal (p.1,p.2.val)

theorem positive_stoppedPrefix_matches [Fintype I] {V : I→Type*}
    [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) {k : I→ℕ} (cal : Flat V) (hc : supportedCalendar μ g cal)
    (w : Prefix k (fun i=>Fin (m i))) (hw : stoppedPrefixWeight μ g k cal w≠0) :
    prefixMatches g cal w := by
  intro p
  by_contra hp
  have hEmpty : (fun z=>(g p.1 z,z)) ⁻¹' {(cal (p.1,p.2.val),w p)}=∅ := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq,Set.mem_empty_iff_false,iff_false]
    rintro ⟨h₁,rfl⟩
    exact hp h₁
  have h := atom_joint_mass (μ p.1) (g p.1) (w p) (cal (p.1,p.2.val))
  have hzero : ((μ p.1).map (fun z=>(g p.1 z,z))) {(cal (p.1,p.2.val),w p)}=0 := by
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),hEmpty,measure_empty]
  rw [hzero] at h
  have hz : atomKernel (μ p.1) (g p.1) (cal (p.1,p.2.val)) {w p}=0 :=
    (mul_eq_zero.mp h).resolve_left (hc (p.1,p.2.val))
  apply hw
  rw [stoppedPrefixWeight_product_atoms]
  exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [hz,ENNReal.toReal_zero])

variable [∀ i,NeZero (m i)]

theorem extend_concat_left (k l : I→ℕ) (a : Prefix k (fun i=>Fin (m i)))
    (b : Prefix l (fun i=>Fin (m i))) (i : I) (j : ℕ) (hj : j<k i) :
    extendCutWord (concatWord k l a b) i j=extendCutWord a i j := by
  rw [extendCutWord,dif_pos (by omega : j<k i+l i),extendCutWord,dif_pos hj]
  change Fin.addCases (motive:=fun _=>Fin (m i))
    (fun n=>a ⟨i,n⟩) (fun n=>b ⟨i,n⟩) (Fin.castAdd (l i) ⟨j,hj⟩)=_
  simp only [Fin.addCases_left]

theorem extend_concat_right (k l : I→ℕ) (a : Prefix k (fun i=>Fin (m i)))
    (b : Prefix l (fun i=>Fin (m i))) (i : I) (j : ℕ) (hj : j<l i) :
    extendCutWord (concatWord k l a b) i (k i+j)=extendCutWord b i j := by
  rw [extendCutWord,dif_pos (by omega : k i+j<k i+l i),extendCutWord,dif_pos hj]
  change Fin.addCases (motive:=fun _=>Fin (m i))
    (fun n=>a ⟨i,n⟩) (fun n=>b ⟨i,n⟩) (Fin.natAdd (k i) ⟨j,hj⟩)=_
  simp only [Fin.addCases_right]

theorem wordMap_concat (C : ∀ i,CodingData (E i) (m i)) (k l : I→ℕ)
    (a : Prefix k (fun i=>Fin (m i))) (b : Prefix l (fun i=>Fin (m i))) (i : I) (z : ℝ) :
    wordMap (C i).S (k i+l i) (extendCutWord (concatWord k l a b) i) z=
       wordMap (C i).S (k i) (extendCutWord a i) (wordMap (C i).S (l i) (extendCutWord b i) z) := by
  rw [wordMap_add,wordMap_same_prefix (C i) _ (extend_concat_left k l a b i),
    wordMap_same_prefix (C i) _ (extend_concat_right k l a b i)]

variable {V : I→Type*} (g : ∀ i,Fin (m i)→V i)
  (s b : ∀ i,Fin (m i)→ℝ) (e σ : ∀ i,V i→ℝ)
  (hs : ∀ i j,s i j=σ i (g i j))
  {δ : ℝ} (hδ : 0<δ) (hE : ∀ i c,δ≤e i c)

include hs in
theorem signedSlope_eq_of_matches (cal : Flat V) (k : I→ℕ)
    (w : Prefix k (fun i=>Fin (m i))) (hw : prefixMatches g cal w) (i : I) :
    prefixSlope (s i) (extendCutWord w i) (k i)=∏ j∈Finset.range (k i),σ i (cal (i,j)) := by
  apply Finset.prod_congr rfl
  intro j hj
  have hj' : j<k i := Finset.mem_range.mp hj
  rw [extendCutWord,dif_pos hj',hs,hw ⟨i,⟨j,hj'⟩⟩]

include hs in
theorem center_concat_actual (C : ∀ i,CodingData (E i) (m i))
    (hMap : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (t : ℝ) (v : State I) (cal : Flat V) (l : I→ℕ)
    (w : Prefix (calCut e hδ hE t (fun i=>(v i).1) cal) (fun i=>Fin (m i)))
    (hw : prefixMatches g cal w) (a : Prefix l (fun i=>Fin (m i))) (i : I) :
    let k := calCut e hδ hE t (fun i=>(v i).1) cal
    centerFromWord C v (concatWord k l w a) i=
       centerFromWord C v w i+Real.exp (-t)*centerFromWord C (nextCalState e σ hδ hE t v cal) a i := by
  intro k
  have h := prefix_affine (C i) (b i) (s i) (hMap i) (extendCutWord w i) (k i)
    (wordMap (C i).S (l i) (extendCutWord a i) (C i).center) (C i).center
  rw [signedSlope_eq_of_matches g s σ hs cal k w hw] at h
  unfold centerFromWord nextCalState
  rw [wordMap_concat,h]
  dsimp only
  let A := wordMap (C i).S (k i) (extendCutWord w i) (C i).center
  let F := ∏ j∈Finset.range (k i),σ i (cal (i,j))
  let B := wordMap (C i).S (l i) (extendCutWord a i) (C i).center
  let c := (C i).center
  let v₀ := (v i).2
  change v₀*(A+F*(B-c)-c)=v₀*(A-c)+Real.exp (-t)*(Real.exp t*v₀*F*(B-c))
  have he : Real.exp (-t)*Real.exp t=1 := by rw [←Real.exp_add,neg_add_cancel,Real.exp_zero]
  calc
    _ = v₀*(A-c)+(Real.exp (-t)*Real.exp t)*(v₀*F*(B-c)) := by rw [he]; ring
    _ = _ := by ring

end MultiplicativeConvolutions.CalendarMiddleGeometry
