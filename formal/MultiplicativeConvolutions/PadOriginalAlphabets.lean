import MultiplicativeConvolutions.RelabelOriginalCoding

/-! Different original source alphabets can be padded to a single finite
size. Added symbols have mass zero; their similarities simply copy an
existing letter. Both original geometric laws are unchanged, so this
does not change the data entering the analytic sublevel estimate. -/
noncomputable section
namespace MultiplicativeConvolutions.PadOriginalAlphabets
open MeasureTheory Set Finset
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.RelabelOriginalCoding
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.GlobalAnalyticSublevel
variable {I : Type*} [Fintype I] (m : I→ℕ)

def size : ℕ := (∑ i,m i)+1
instance : NeZero (size m) := ⟨Nat.succ_ne_zero _⟩

def embed (i : I) (j : Fin (m i)) : Fin (size m) :=
  ⟨j.val,j.isLt.trans_le ((Finset.single_le_sum (f:=m) (fun _ _=>Nat.zero_le _) (mem_univ i)).trans (Nat.le_succ _))⟩

def decode [∀ i,NeZero (m i)] (i : I) (j : Fin (size m)) : Fin (m i) :=
  if h : j.val<m i then ⟨j.val,h⟩ else 0

theorem decode_embed [∀ i,NeZero (m i)] (i : I) (j : Fin (m i)) : decode m i (embed m i j)=j := by
  simp [decode,embed,j.isLt]

def paddedLaw (μ : ∀ i,Measure (Fin (m i))) (i : I) := (μ i).map (embed m i)
instance (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (i : I) :
    IsProbabilityMeasure (paddedLaw m μ i) := Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

theorem decodedLaw [∀ i,NeZero (m i)] (μ : ∀ i,Measure (Fin (m i))) (i : I) :
    (paddedLaw m μ i).map (decode m i)=μ i := by
  rw [paddedLaw,Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  have h : decode m i ∘ embed m i=id := funext (decode_embed m i)
  rw [h,Measure.map_id]

theorem source_laws [∀ i,NeZero (m i)] (E : I→Set ℝ) (S : ∀ i,CodingData (E i) (m i))
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (i : I) :
    rawLaw (relabel (S i) (decode m i)) (paddedLaw m μ i)=rawLaw (S i) (μ i) ∧
    centeredLaw (relabel (S i) (decode m i)) (paddedLaw m μ i)=centeredLaw (S i) (μ i) :=
  relabel_pushforwards (S i) _ _ _ (decodedLaw m μ i)

end MultiplicativeConvolutions.PadOriginalAlphabets
