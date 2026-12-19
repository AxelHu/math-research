import ConditionalPowers.OriginalSchubertChart
import ConditionalPowers.Ranks
import Mathlib.Tactic
noncomputable section
open Set Function
open scoped ENNReal
namespace ConditionalPowers.OriginalSchubertExceptions
variable {P X Z Y:Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
def rankOn (H:X→L[ℝ]Y) (T:X→L[ℝ]Z) (C:P→L[ℝ](Z→L[ℝ]Y)) (W:Submodule ℝ X) (a:P):ℕ:=
  Module.finrank ℝ ((H.comp W.subtypeL)+(C a).comp (T.comp W.subtypeL)).range
/-- Countably many Schubert varieties from the actual fixed witness
subspaces. Simultaneously exclude all proper rank-plus-cost failures and
the whole-space rank failure, with the rounded, rather than real, loss. -/
theorem bound {ι:Type*} [Countable ι] (H:X→L[ℝ]Y) (T:X→L[ℝ]Z) (coord:∀ x,H x=0 → T x=0 → x=0)
    (C:P→L[ℝ](Z→L[ℝ]Y)) (sur:Surjective C) (W:ι→Submodule ℝ X) (h:ι→ℝ) (t:ℝ)
    (low:∀ i,t≤Module.finrank ℝ (W i)+h i):
    let k:=Module.finrank ℝ Y
    let b:=Module.finrank ℝ P
    let r:=rankOn H T C
    ∃ (L : Set (ι×ℕ)),(∀ l∈L,l.2<k ∧ l.2≤Module.finrank ℝ (W l.1) ∧ (l.2:ℝ)+h l.1≤k) ∧
       {a:P | ∃ i,r (W i) a<k ∧ (r (W i) a:ℝ)+h i≤k} ⊆ ⋃ l:L,{a:P|r (W l.val.1) a≤l.val.2} ∧
       (∀ l:L,dimH {a:P|r (W l.val.1) a≤l.val.2} ≤ ((b-(k-l.val.2)*(Module.finrank ℝ (W l.val.1)-l.val.2):ℕ):ℝ≥0∞)) ∧
       dimH (⋃ l:L,{a:P|r (W l.val.1) a≤l.val.2}) ≤ ((b-(⌈t⌉₊-k):ℕ):ℝ≥0∞):=by
  classical
  intro k b r
  let L:Set (ι×ℕ):={l | l.2<k ∧ l.2≤Module.finrank ℝ (W l.1) ∧ (l.2:ℝ)+h l.1≤k}
  have upper (i:ι) (a:P):r (W i) a≤Module.finrank ℝ (W i):=by
    let B:=((H.comp (W i).subtypeL)+(C a).comp (T.comp (W i).subtypeL)).toLinearMap
    have hdim:=B.finrank_range_add_finrank_ker;change Module.finrank ℝ B.range≤_;omega
  have part (l:L):dimH {a:P|r (W l.val.1) a≤l.val.2} ≤ ((b-(k-l.val.2)*(Module.finrank ℝ (W l.val.1)-l.val.2):ℕ):ℝ≥0∞):=by
    let V:=W l.val.1
    exact OriginalSchubertChart.bound (H.comp V.subtypeL) (T.comp V.subtypeL)
      (fun x hx tx=>Subtype.ext (coord x.val hx tx)) C sur l.val.2 l.property.1.le l.property.2.1
  refine ⟨L,fun _ hl=>hl,?_,part,?_⟩
  · rintro a ⟨i,rk,bad⟩;exact mem_iUnion.mpr ⟨⟨(i,r (W i) a),rk,upper i a,bad⟩,show r (W i) a≤r (W i) a from le_rfl⟩
  · rw [dimH_iUnion]; apply iSup_le;intro l;apply (part l).trans
    exact Nat.cast_le.mpr (Nat.sub_le_sub_left (by
      have hh:=codimension_loss (low l.val.1) l.property.2.2 l.property.1
      omega) _)
#print axioms bound
end ConditionalPowers.OriginalSchubertExceptions
