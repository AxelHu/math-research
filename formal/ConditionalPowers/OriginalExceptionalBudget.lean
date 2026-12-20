import ConditionalPowers.OriginalCountablePlanes
import ConditionalPowers.OriginalAnalyticRankTests
import Mathlib.Tactic
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ConditionalPowers.OriginalExceptionalBudget
open OriginalCountablePlanes
variable {Z X:Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
omit [FiniteDimensional ℝ Z] in
/-- The whole-space source witness recovers the exact inequality
between the generic rank and the real dimension, including integers. -/
theorem rank {k q:ℕ} (G:X→Z) (U:Set X) (t:ℝ)
    (upper:∀ x∈U,Module.finrank ℝ (fderiv ℝ G x).range≤q+k)
    (whole:∃ x∈U,t≤OriginalAnalyticRankTests.rankOn G ⊤ x):
    ⌈t⌉₊-k≤q:=by
  obtain ⟨x,hx,h⟩:=whole
  let J:=fderiv ℝ G x
  have incl:(J.comp (⊤:Submodule ℝ X).subtypeL).range≤J.range:=by rintro y ⟨v,rfl⟩;exact ⟨v.val,rfl⟩
  have r:= (Submodule.finrank_mono incl).trans (upper x hx)
  have u:t≤((q+k:ℕ):ℝ):=h.trans (by exact_mod_cast r)
  have ceil':⌈t⌉₊≤q+k:=Nat.ceil_le.mpr u
  omega
/-- The smaller Borel remainder does not spoil the advertised single
exception dimension. Every individual Schubert variety obeys it too. -/
theorem total {k b q:ℕ} {t:ℝ} (le:⌈t⌉₊-k≤q) (p:Submodule ℝ Z→Prop)
    (good:Except k ((b-(⌈t⌉₊-k):ℕ):ℝ≥0∞) ((b-q:ℕ):ℝ≥0∞) p):
    ∃ (B:Set (Submodule ℝ Z×ℕ)) (R:Set (Z→L[ℝ]Z)),B.Countable ∧ MeasurableSet R ∧
      dimH R≤((b-q:ℕ):ℝ≥0∞) ∧
      (∀ w∈B,dimH (OriginalGlobalSchubert.variety k w.1 w.2)≤((b-(⌈t⌉₊-k):ℕ):ℝ≥0∞)) ∧
      dimH (Bad k B∪R)≤((b-(⌈t⌉₊-k):ℕ):ℝ≥0∞) ∧
      ∀ K:Submodule ℝ Z,Module.finrank ℝ K=k → K.starProjection∉Bad k B∪R → p K:=by
  obtain ⟨B,R,ct,bd,mr,rd,result⟩:=good
  refine ⟨B,R,ct,mr,rd,?_,?_,result⟩
  · intro w hw;apply (dimH_mono ?_).trans bd
    intro x hx;exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hw,hx⟩⟩
  · rw [dimH_union];exact max_le bd (rd.trans (by exact_mod_cast Nat.sub_le_sub_left le b))
#print axioms rank
#print axioms total
end ConditionalPowers.OriginalExceptionalBudget
