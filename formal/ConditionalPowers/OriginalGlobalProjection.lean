import ConditionalPowers.OriginalGlobalSchubert
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalGlobalProjection
open OriginalPlaneAtlas OriginalGlobalSchubert
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace (Z→L[ℝ]Z)] [BorelSpace (Z→L[ℝ]Z)]
/-- The finite atlas yields the countable family of full Schubert
varieties and a Borel remainder in the usual projector-gap metric.
The predicate is evaluated on the original plane, not on a chart. -/
theorem assemble {ι:Type*} [Countable ι] {m k q:ℕ} (B:Module.Basis (Fin m) ℝ Z)
    (h:ι→ℝ) (t:ℝ) (Good:Submodule ℝ Z→Prop)
    (chart:∀ j:Index m k,∃ (W:ι→Submodule ℝ Z) (L:Set (ι×ℕ)) (R:Set (E (k*(m-k)))),
      (∀ i,t≤Module.finrank ℝ (W i)+h i) ∧
      (∀ l∈L,l.2<k ∧ l.2≤Module.finrank ℝ (W l.1) ∧ (l.2:ℝ)+h l.1≤k) ∧
      dimH R≤((k*(m-k)-q:ℕ):ℝ≥0∞) ∧
      ∀ a∉(⋃ l:L,{a|Module.finrank ℝ ((Q B j a).comp (W l.val.1).subtypeL).range≤l.val.2})∪R,
        Good (Q B j a).kerᗮ):
    ∃ (W:Index m k→ι→Submodule ℝ Z) (L:Index m k→Set (ι×ℕ)) (R:Set (Z→L[ℝ]Z)),
      let Bad:=⋃ (j:Index m k) (l:L j),variety k (W j l.val.1) l.val.2
      (∀ j (l:L j),dimH (variety k (W j l.val.1) l.val.2)≤
        ((k*(m-k)-(k-l.val.2)*(Module.finrank ℝ (W j l.val.1)-l.val.2):ℕ):ℝ≥0∞)) ∧
      dimH Bad≤((k*(m-k)-(⌈t⌉₊-k):ℕ):ℝ≥0∞) ∧ MeasurableSet R ∧ dimH R≤((k*(m-k)-q:ℕ):ℝ≥0∞) ∧
      ∀ K:Submodule ℝ Z,Module.finrank ℝ K=k → K.starProjection∉Bad∪R → Good K:=by
  classical
  choose W L R cost valid rd applyChart using chart
  let unionR:=⋃ j:Index m k,(fun a=>(Q B j a).kerᗮ.starProjection) '' R j
  obtain ⟨rem,sub,mr,hr⟩:=OriginalExceptionalHull.exists_hull unionR _ (join B R _ rd)
  have each (j) (l:L j):dimH (variety k (W j l.val.1) l.val.2)≤
    ((k*(m-k)-(k-l.val.2)*(Module.finrank ℝ (W j l.val.1)-l.val.2):ℕ):ℝ≥0∞):=
    bound B _ _ (valid j l.val l.property).1.le (valid j l.val l.property).2.1
  refine ⟨W,L,rem,each,?_,mr,hr,?_⟩
  · rw [dimH_iUnion];apply iSup_le;intro j
    rw [dimH_iUnion];apply iSup_le;intro l
    apply (each j l).trans;apply Nat.cast_le.mpr;apply Nat.sub_le_sub_left
    have hh:=codimension_loss (cost j l.val.1) (valid j _ l.property).2.2 (valid j _ l.property).1
    omega
  · intro K hk good
    obtain ⟨j,a,eq⟩:=cover B K hk
    have eq':(Q B j a).kerᗮ.starProjection=K.starProjection:=congrArg (fun U:Submodule ℝ Z=>U.starProjection) eq
    rw [←eq];apply applyChart j a
    rintro (bad|r)
    · obtain ⟨l,hl⟩:=mem_iUnion.mp bad
      apply good;apply Or.inl;apply mem_iUnion.mpr ⟨j,?_⟩;apply mem_iUnion.mpr ⟨l,?_⟩
      refine ⟨⟨K,hk,rfl⟩,?_⟩
      rw [←eq',chart_rank];exact hl
    · exact good (Or.inr (sub (mem_iUnion.mpr ⟨j,a,r,eq'⟩)))
#print axioms assemble
end ConditionalPowers.OriginalGlobalProjection
