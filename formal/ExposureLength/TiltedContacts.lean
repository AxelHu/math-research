import ExposureLength.QuantSupport

/-! The new maximum has the same normal cone. The two-form test
turns every strict polar contact into a genuine contact in K. -/

noncomputable section
namespace TangentChains.Depth

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {R T : E → ℝ} {h g : E →ₗ[ℝ] ℝ}
    {x : E} {F : ι → E →ₗ[ℝ] ℝ}

theorem TiltData.normal_eq (a : TiltData K R h g x F) (hm : MaximumOn K (adjoin g F) T) :
    (∀ p ∈ K, 0 ≤ T p) ∧ DualFace K T = DualFace K R := by
  have hn (p : E) (hp : p ∈ K) : 0 ≤ T p :=
    (a.support.mem p hp).1.trans ((hm p hp).1 none)
  have hh (p : E) (hp : p ∈ K) (ht : T p = 0) : h p = 0 := by
    rcases (a.normal p hp).1.eq_or_lt with hz|hv
    · exact hz.symm
    have h0 := le_antisymm (((hm p hp).1 none).trans_eq ht) (a.support.mem p hp).1
    obtain ⟨i,hi⟩ := a.cover p ⟨hp,hv,h0⟩
    exact (hi.not_ge (((hm p hp).1 (some i)).trans_eq ht)).elim
  refine ⟨hn,Set.Subset.antisymm ?_ (a.controls.zero hh)⟩
  intro f hf p hp
  refine ⟨(hf p hp).1,fun hz => (hf p hp).2 ?_⟩
  obtain ⟨i,hi⟩ := (hm p hp).2
  rw [← hi]
  cases i with
  | none => exact (a.support.mem p hp).2 hz
  | some j => exact a.zeros p ⟨hp,hz⟩ j

variable [Fintype ι] [Nonempty ι]

theorem TiltData.contact (a : TiltData K R h g x F) (hc : ConeHyp K)
    (hd : DominationFor K (Fin 2)) (hm : MaximumOn K (adjoin g F) T) :
    ContactLimit K T g := by
  intro ε hε
  obtain ⟨q,hq,hn,y,hy,hpos,h0,hf⟩ := a.near_support hε
  obtain ⟨p,hp,hp',he,hl⟩ := transfer_exposed hc hd hy a.normal hpos hq h0 a.zeros hf
  have hg : 0 < g p := by
    rcases (a.support.mem p hp).1.eq_or_lt with hz|ht
    · obtain ⟨i,hi⟩ := a.cover p ⟨hp,hp',hz.symm⟩
      exact (hi.not_ge (hl i).le).elim
    exact ht
  have ht : g p = T p := by
    refine le_antisymm ((hm p hp).1 none) ?_
    obtain ⟨i,hi⟩ := (hm p hp).2
    rw [← hi]
    cases i with
    | none => exact le_rfl
    | some j => exact ((hl j).trans hg).le
  exact ⟨q,(a.normal_eq hm).2.ge hq,hn,p,hp,hg.trans_eq ht,he,ht⟩

theorem TiltData.unstable (a : TiltData K R h g x F) (hc : ConeHyp K)
    (hd : DominationFor K (Fin 2)) (hm : MaximumOn K (adjoin g F) T) :
    ¬Stable K T :=
  (a.contact hc hd hm).lower ((a.normal_eq hm).2.ge a.support.mem)
    (fun p hp => ⟨(hm p hp).1 none,le_rfl⟩) (Set.Subset.refl _)

end TangentChains.Depth
