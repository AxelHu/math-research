import ConditionalPowers.OriginalSchubertExceptions
import ConditionalPowers.OriginalAnalyticRankTests
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
open scoped ENNReal
namespace ConditionalPowers.OriginalSchubertToSource
variable {X Z Y T P:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
/-- Away from the explicit countable Schubert union, every genuine
source restriction passes its rank test almost surely. The witnesses
for the Schubert varieties may all be different source points; they are
not required to belong to the support or to have nonzero mass. -/
theorem source {ι:Type*} [Countable ι] (μ:Measure X) (U:Set X) (ou:IsOpen U)
    (zero:∀ f:X→ℝ,AnalyticOnNhd ℝ f U → (∃ z∈U,f z≠0) → ∀ᵐ x ∂μ.restrict U,f x≠0)
    (G:X→Z) (an:AnalyticOnNhd ℝ G U) (H:Z→L[ℝ]Y) (T':Z→L[ℝ]T) (coord:∀ z,H z=0 → T' z=0 → z=0)
    (C:P→L[ℝ](T→L[ℝ]Y)) (sur:Surjective C) (V:ι→Submodule ℝ X) (whole:ι)
    (h:ι→ℝ) (hw:h whole=0) (pos:∀ i,i≠whole → 0<h i) (t:ℝ)
    (dim:∀ i,∃ x∈U,t≤OriginalAnalyticRankTests.rankOn G (V i) x+h i):
    let k:=Module.finrank ℝ Y
    let b:=Module.finrank ℝ P
    let Q:=fun a:P=>H+(C a).comp T'
    ∃ (W:ι→Submodule ℝ Z) (L:Set (ι×ℕ)),
      let Bad:=⋃ l:L,{a:P|OriginalSchubertExceptions.rankOn H T' C (W l.val.1) a≤l.val.2}
      (∀ i,t≤Module.finrank ℝ (W i)+h i) ∧
      (∀ l∈L,l.2<k ∧ l.2≤Module.finrank ℝ (W l.1) ∧ (l.2:ℝ)+h l.1≤k) ∧
      (∀ l:L,dimH {a:P|OriginalSchubertExceptions.rankOn H T' C (W l.val.1) a≤l.val.2}≤
          ((b-(k-l.val.2)*(Module.finrank ℝ (W l.val.1)-l.val.2):ℕ):ℝ≥0∞)) ∧
      dimH Bad≤((b-(⌈t⌉₊-k):ℕ):ℝ≥0∞) ∧
      ∀ a∉Bad,∀ᵐ x ∂μ.restrict U,
        Surjective ((Q a).comp (fderiv ℝ G x)) ∧ ∀ i,i≠whole →
        (k:ℝ)<Module.finrank ℝ (((Q a).comp (fderiv ℝ G x)).comp (V i).subtypeL).range+h i:=by
  classical
  intro k b Q
  choose w uw high using dim
  let j:=fun i=>(fderiv ℝ G (w i)).comp (V i).subtypeL
  let W:=fun i=>(j i).range
  obtain ⟨L,valid,exc,each,bound⟩:=OriginalSchubertExceptions.bound H T' coord C sur W h t high
  refine ⟨W,L,high,valid,each,bound,?_⟩;intro a ha
  let r:=fun i=>OriginalSchubertExceptions.rankOn H T' C (W i) a
  have clean (i:ι):¬(r i<k ∧ (r i:ℝ)+h i≤k):=fun p=>ha (exc ⟨i,p⟩)
  have hit (i:ι):r i=Module.finrank ℝ ((Q a).comp (j i)).range:=by
    have eq:((H.comp (W i).subtypeL)+(C a).comp (T'.comp (W i).subtypeL)).range=((Q a).comp (j i)).range:=by
      ext z;constructor
      · rintro ⟨⟨_,v,hv⟩,rfl⟩;exact ⟨v,congrArg (Q a) hv⟩
      · rintro ⟨v,rfl⟩;exact ⟨⟨(j i) v,⟨v,rfl⟩⟩,rfl⟩
    exact congrArg (fun V:Submodule ℝ Y=>Module.finrank ℝ V) eq
  have ae (i:ι):∀ᵐ x ∂μ.restrict U,r i≤Module.finrank ℝ (((Q a).comp (fderiv ℝ G x)).comp (V i).subtypeL).range:=by
    letI : NormedAddCommGroup ((V i)→L[ℝ]Y):=ContinuousLinearMap.toNormedAddCommGroup
    letI : NormedSpace ℝ ((V i)→L[ℝ]Y):=ContinuousLinearMap.toNormedSpace
    let A:=fun x:X=>((Q a).comp (fderiv ℝ G x)).comp (V i).subtypeL
    let pre:=(ContinuousLinearMap.compL ℝ (V i) X Y).flip (V i).subtypeL
    let post:=(ContinuousLinearMap.compL ℝ X Z Y) (Q a)
    have az:AnalyticOnNhd ℝ A U:=fun v hv=>(pre.analyticAt _).comp ((post.analyticAt _).comp (an.fderiv_of_isOpen ou v hv))
    rw [hit];exact OriginalAnalyticRank.maximal μ U zero A az (w i) (uw i)
  filter_upwards [ae_all_iff.mpr ae] with x hx
  constructor
  · apply LinearMap.range_eq_top.mp;apply Submodule.eq_top_of_finrank_eq
    have low:k≤r whole:=le_of_not_gt (fun hl=>clean whole ⟨hl,by rw [hw,add_zero];exact_mod_cast hl.le⟩)
    have sub:(((Q a).comp (fderiv ℝ G x)).comp (V whole).subtypeL).range≤((Q a).comp (fderiv ℝ G x)).range:=by
      rintro _ ⟨v,rfl⟩;exact ⟨v.val,rfl⟩
    exact le_antisymm (Submodule.finrank_le _) ((low.trans (hx whole)).trans (Submodule.finrank_mono sub))
  · intro i hi
    by_contra! le
    have a1:(r i:ℝ)+h i≤k:=(add_le_add (Nat.cast_le.mpr (hx i)) le_rfl).trans le
    have a2:(r i:ℝ)<k:=by linarith [pos i hi]
    exact clean i ⟨by exact_mod_cast a2,a1⟩
#print axioms source
end ConditionalPowers.OriginalSchubertToSource
