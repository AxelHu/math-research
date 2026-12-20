import TangentChains.NecessarySections
import TangentChains.SectionSelection

/-! Stability of all maxima with m terms is exactly closedness
of supporting contacts after at most m - 1 homogeneous cuts. -/

noncomputable section
namespace TangentChains.Sections

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {h g : E →ₗ[ℝ] ℝ} {F : ι → E →ₗ[ℝ] ℝ}
    {R : E → ℝ} {m : ℕ}

theorem closure_of_limit (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hg : g ∈ DualFace K R) (hh : h ∈ DualFace K R) (hb : Controls K R h)
    (hu : ContactLimit K R g) (s : Finset ι) :
    LinearMap.toContinuousLinearMap g ∈ closure (contacts K h (cuts F g s)) := by
  have he := face_of_control hh hb
  have hg' : g ∈ DualFace K h := he.ge hg
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q,hq,hn,p,hp,hr,hz,ha⟩ := hu ε hε
  have hpos : 0 < h p := lt_of_le_of_ne (hh p hp).1 fun h0 =>
    hr.ne' (ha.symm.trans ((hg' p hp).2 h0.symm))
  refine ⟨LinearMap.toContinuousLinearMap q,mem_contacts hc (he.ge hq) hp hpos hz ?_,?_⟩
  · intro i
    exact sub_nonpos.mpr (((hm p hp).1 i).trans_eq ha.symm)
  rw [dist_comm,dist_eq_norm,← map_sub]
  exact hn

theorem unstable_section [Fintype ι]
    (hc : ConeHyp K) (hm : MaximumOn K F R) (hr : ∀ p ∈ K, 0 ≤ R p)
    (hs : ¬Stable K R) :
    ∃ h ∈ DualFace K R, DualFace K h = DualFace K R ∧
      ∃ a ∈ stdSimplex ℝ ι, ∃ s : Finset ι, s ⊆ live K F R ∧ s.card < Fintype.card ι ∧
        s.card + 1 + Module.finrank ℝ (Submodule.span ℝ (zeros K R)) < Module.finrank ℝ E ∧
        LinearMap.toContinuousLinearMap (average F a) ∈
          closure (contacts K h (cuts F (average F a) s)) \ contacts K h (cuts F (average F a) s) := by
  obtain ⟨a,ha,hg,hu⟩ := supporting_limit hc hm hr hs
  obtain ⟨h,hh,hb⟩ := face_gauge K R
  have hctrl : Controls K R h := hb
  obtain ⟨s,hsub,hsmall,hdim,hmiss,_⟩ :=
    select_section hc hm hr ha hg hu.positive hh (hu.unbounded hg hh hctrl)
  exact ⟨h,hh,face_of_control hh hctrl,a,ha,s,hsub,hsmall,hdim,
    closure_of_limit hc hm hg hh hctrl hu s,hmiss⟩

theorem stable_iff_closed (hc : ConeHyp K) :
    StableFor K (Fin m) ↔ ClosedSections K m := by
  refine ⟨closed_of_stable hc,?_⟩
  intro h F R hm hr
  by_contra hs
  obtain ⟨v,hv,_,a,_,s,_,hb,_,hl,hn⟩ := unstable_section hc hm hr hs
  have hclosed := h v (fun p hp => (hv p hp).1) s (by simpa using hb)
    (cuts F (average F a) s)
  exact hn (hclosed.closure_subset hl)

end TangentChains.Sections
