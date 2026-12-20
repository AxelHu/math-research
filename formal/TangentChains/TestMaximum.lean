import TangentChains.Sections

/-! Given a point outside the contact set, test the maximum of g
and all g + Lᵢ. Its zeros are contained in the zero face of h. -/

noncomputable section
namespace TangentChains.Sections

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {h g : E →ₗ[ℝ] ℝ} {L : ι → E →ₗ[ℝ] ℝ}
    {R : E → ℝ}

theorem test_maximum (hc : ConeHyp K) (hh : h ∈ DualPos K)
    (hg : g ∈ DualFace K h) (hn : LinearMap.toContinuousLinearMap g ∉ contacts K h L)
    (hm : MaximumOn K (adjoin g fun i => g + L i) R) :
    (∀ p ∈ K, 0 ≤ R p) ∧ h ∈ DualFace K R ∧ DualFace K h ⊆ DualFace K R := by
  have hb (p : E) (hp : p ∈ K) : g p ≤ R p := (hm p hp).1 none
  have he (p : E) (hp : p ∈ K) (hz : R p = 0) : h p = 0 := by
    by_contra hh'
    have hv : g p = 0 := le_antisymm ((hb p hp).trans_eq hz) (hg p hp).1
    refine hn (mem_contacts hc hg hp (lt_of_le_of_ne (hh p hp) (Ne.symm hh')) hv ?_)
    intro i
    have ht : g p + L i p ≤ R p := (hm p hp).1 (some i)
    rwa [hz,hv,zero_add] at ht
  refine ⟨fun p hp => (hg p hp).1.trans (hb p hp),fun p hp => ⟨hh p hp,he p hp⟩,?_⟩
  intro f hf p hp
  exact ⟨(hf p hp).1,fun hz => (hf p hp).2 (he p hp hz)⟩

theorem test_instability (hc : ConeHyp K) (hh : h ∈ DualPos K)
    (hg : g ∈ DualFace K h) (hn : LinearMap.toContinuousLinearMap g ∉ contacts K h L)
    (hm : MaximumOn K (adjoin g fun i => g + L i) R)
    (hl : LinearMap.toContinuousLinearMap g ∈ closure (contacts K h L)) :
    ¬Stable K R := by
  obtain ⟨_,hf,hs⟩ := test_maximum hc hh hg hn hm
  have hu : ContactLimit K R g := by
    intro ε hε
    obtain ⟨q,⟨hq,p,hp,h0,he,hi⟩,hd⟩ := Metric.mem_closure_iff.mp hl ε hε
    have hv : R p = g p := by
      refine le_antisymm ?_ ((hm p hp).1 none)
      obtain ⟨i,ht⟩ := (hm p hp).2
      rw [← ht]
      cases i with
      | none => exact le_rfl
      | some i => exact add_le_of_nonpos_right (hi i)
    have hpos : 0 < R p := lt_of_le_of_ne ((hg p hp).1.trans_eq hv.symm) fun hzero =>
      zero_ne_one (((hf p hp).2 hzero.symm).symm.trans h0)
    rw [dist_comm,dist_eq_norm] at hd
    exact ⟨q.toLinearMap,hs hq,hd,p,hp,hpos,he,hv.symm⟩
  exact hu.lower (hs hg) (fun p hp => ⟨(hm p hp).1 none,le_rfl⟩) (Set.Subset.refl _)

end TangentChains.Sections
