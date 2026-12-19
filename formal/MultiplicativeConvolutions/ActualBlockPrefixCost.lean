import MultiplicativeConvolutions.PrefixPreservationCost
import MultiplicativeConvolutions.OriginalCanonicalPrefixOffset
import MultiplicativeConvolutions.ActualAffineCalendarCoding

/-! Apply the finite entropy comparison to the *actual* raw and
canonical affine block centers on all arms at once. The entropy loss
is logarithmic in the number of labels, rather than in the size of the
exponential block alphabet. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualBlockPrefixCost
open Set Finset MeasureTheory
open MultiplicativeConvolutions.PrefixPreservationCost
open MultiplicativeConvolutions.FinitePosteriorTable
open MultiplicativeConvolutions.OriginalCanonicalPrefixOffset
open MultiplicativeConvolutions.BlockLabelMultiplicity
open MultiplicativeConvolutions.CanonicalBlockModel
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.DependentStoppedCalendarLaw
open MultiplicativeConvolutions.ActualAffineCalendarCoding
open MultiplicativeConvolutions.BlockedAffineCoding
open MultiplicativeConvolutions.BlockedSpareCoefficients
open MultiplicativeConvolutions.BlockedSpareResampling
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.EncodedBlockLaw
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.ShiftedGridCoarseLists
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
    (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (b s : ∀ i,Fin (m i)→ℝ) (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (u v : ∀ i,Fin (m i)) (huv : ∀ i,u i≠v i) {h : ℕ} (hh : 1<h) (K : ℕ)

abbrev BlockIndex (I : Type*) (K : ℕ) := Σ _ : I,Fin K
abbrev BWord (m : I→ℕ) (h K : ℕ) := ∀ j : BlockIndex I K, BlockCode (m j.1) h

def sideData {m : I→ℕ} [∀ i,NeZero (m i)] (u v : ∀ i,Fin (m i)) {h : ℕ} (hh : 1<h) {K : ℕ} (w : BWord m h K) (j : BlockIndex I K) := encodedSide (u j.1) (v j.1) hh (w j)

def shiftData (b s : ∀ i,Fin (m i)→ℝ) (u v : ∀ i,Fin (m i)) {h : ℕ} (hh : 1<h) (K : ℕ) (v₀ : State I) (q : ∀ j : BlockIndex I K,Letter (s j.1) (u j.1) (v j.1) hh) (a : BlockIndex I K→Bool) (i : I) :=
    (v₀ i).2*offset (pairGap (b i) (s i) (u i) (v i)) K
      (fun l=>if hl : l<K then ((q ⟨i,⟨l,hl⟩⟩).val.1,a ⟨i,⟨l,hl⟩⟩) else (0,false))

set_option maxHeartbeats 300000 in
omit [Fintype I] in
include hC huv in
theorem actual_offset (v₀ : State I) :
    let n := fun _ : I=>K
    let G := fun j : BlockIndex I K=>observed (s j.1) (u j.1) (v j.1) hh
    let X := fun w : BWord m h K=>centerFromWord (fun i=>blockedCoding (C i) (zero_lt_one.trans hh)) v₀ (n:=n) w
    let Y := fun w : BWord m h K=>centerFromWord (fun i=>canonicalCoding (C i) (u i) (v i) hh) v₀ (n:=n) w
    ∀ w i,X w i=Y w i+shiftData b s u v hh K v₀ (fun j=>G j (w j)) (sideData u v hh w) i := by
  intro n G X Y w i
  let path := extendCutWord (m:=fun i=>Fintype.card (Fin h→Fin (m i))) (n:=n) w i
  have hx := prefix_offset (C i) (b i) (s i) (hC i) (huv i) hh K path (C i).center
  have hoff := offset_prefix_congr (pairGap (b i) (s i) (u i) (v i)) K
    (fun l=>(encodedSlope (s i) (path l),encodedSide (u i) (v i) hh (path l)))
    (fun l=>if hl : l<K then (((G ⟨i,⟨l,hl⟩⟩ (w ⟨i,⟨l,hl⟩⟩))).val.1,sideData u v hh w ⟨i,⟨l,hl⟩⟩) else (0,false))
    (fun l hl=>by change (encodedSlope (s i) (if hj : l<K then w ⟨i,⟨l,hj⟩⟩ else 0),encodedSide (u i) (v i) hh (if hj : l<K then w ⟨i,⟨l,hj⟩⟩ else 0))=_; simp only [dif_pos hl];rfl)
  change (v₀ i).2*(wordMap (blockedCoding (C i) (zero_lt_one.trans hh)).S K path (C i).center-(C i).center)=
    (v₀ i).2*(wordMap (canonicalCoding (C i) (u i) (v i) hh).S K path (C i).center-(C i).center)+_
  rw [hx,hoff];unfold shiftData;ring

set_option maxHeartbeats 300000 in
private def derivedCost (v₀ : State I) (r : ℝ) (hr : 0<r) :=
  fixed_prefix_cost (J:=BlockIndex I K) (I:=I) (T:=BlockIndex I K→Bool)
    (A:=fun j=>BlockCode (m j.1) h) (L:=fun j=>Letter (s j.1) (u j.1) (v j.1) hh)
    (fun j=>encodedBlockMeasure h (μ j.1)) (fun j=>observed (s j.1) (u j.1) (v j.1) hh)
    (fun w=>centerFromWord (fun i=>blockedCoding (C i) (zero_lt_one.trans hh)) v₀ (n:=fun _=>K) w)
    (fun w=>centerFromWord (fun i=>canonicalCoding (C i) (u i) (v i) hh) v₀ (n:=fun _=>K) w)
    (sideData u v hh) (shiftData b s u v hh K v₀) r hr (actual_offset C b s hC u v huv hh K v₀)
attribute [local irreducible] Finset.univ Fintype.elems Finset.pi H row prior word shiftedIndex
set_option maxHeartbeats 220000 in
include hC huv in
theorem original_block_center_cost (v₀ : State I) (r : ℝ) (hr : 0<r) :
    let n := fun _ : I=>K
    let ρ := fun j : BlockIndex I K=>encodedBlockMeasure h (μ j.1)
    let G := fun j : BlockIndex I K=>observed (s j.1) (u j.1) (v j.1) hh
    let X := fun w : BWord m h K=>centerFromWord (fun i=>blockedCoding (C i) (zero_lt_one.trans hh)) v₀ (n:=n) w
    let Y := fun w : BWord m h K=>centerFromWord (fun i=>canonicalCoding (C i) (u i) (v i) hh) v₀ (n:=n) w
    H (word ρ) (fun w=>shiftedIndex r 0 (X w))≤
      (∑ z,prior ρ G z*H (row ρ G z) (fun w=>shiftedIndex r 0 (Y w)))+
        Real.log (Fintype.card (∀ j : BlockIndex I K,Letter (s j.1) (u j.1) (v j.1) hh))+
        Real.log (Fintype.card (BlockIndex I K→Bool))+Real.log (5^(Fintype.card I):ℕ) := by
  intro n ρ G X Y
  have H₀ := derivedCost C μ b s hC u v huv hh K v₀ r hr
  have hα : (fun a b : BlockIndex I K=>Classical.propDecidable (a=b)) =
      (fun a b : BlockIndex I K=>Sigma.instDecidableEqSigma a b) := Subsingleton.elim _ _
  rw [hα] at H₀
  exact H₀
end MultiplicativeConvolutions.ActualBlockPrefixCost
