import ExposureLength.LimitMajorant

/-! The deletion theorem for arbitrary limiting minorants.
Keeping every convex-combination support already keeps all
positive limiting minorants and all of their contacts. -/

noncomputable section
namespace TangentChains.LimitRank

open Reduction Deletion Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {F : ι → E →ₗ[ℝ] ℝ}
    {V : E → ℝ} {s : Finset ι}

theorem all_minorants_iff (hk : ConeHyp K) (hm : MaximumOn K F R) (V : E → ℝ) :
    (∀ g, Support K R g → ∀ x ∈ K, g x ≤ V x) ↔
    (∀ w ∈ stdSimplex ℝ ι, Support K R (average F w) →
      ∀ x ∈ K, average F w x ≤ V x) := by
  refine ⟨fun h _ _ a => h _ a,?_⟩
  intro h g a
  obtain ⟨w,hw,b,hb⟩ := a.majorant hk hm
  exact fun x hx => (hb x hx).trans (h _ hw b x hx)

omit [Fintype ι] in
theorem Support.transfer (a : Support K R g) (he : Exact K F R s V)
    (hb : ∀ x ∈ K, g x ≤ V x) : Support K V g :=
  ⟨he.face_eq.symm ▸ a.normal,hb,he.limit hb a.contact⟩

theorem Support.delete (a : Support K R g) (hk : ConeHyp K) (hm : MaximumOn K F R) :
    ∃ (s : Finset ι) (V : E → ℝ), Exact K F R s V ∧ priced K R s.card ∧
      Support K V g ∧ (∀ x ∈ K, g x = R x → V x = R x) ∧ ¬Stable K V := by
  obtain ⟨w,hw,b,hb⟩ := a.majorant hk hm
  obtain ⟨s,V,hV,hc,hle,_,_,_,hs⟩ := support_delete hk hm a.nonnegative
    b.normal (mean_hull hw F) b.contact
  have hg : ∀ x ∈ K, g x ≤ V x := fun x hx => (hb x hx).trans (hle x hx)
  exact ⟨s,V,hV,hc,a.transfer hV hg,fun _ hx => hV.contact hg hx,hs⟩

theorem simultaneous_low (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) (hu : ¬Stable K R)
    (hd : finrank ℝ E ≤ finrank ℝ (flatSpace K R) + 3) :
    ∃ (s : Finset ι) (V : E → ℝ), Exact K F R s V ∧ priced K R s.card ∧ ¬Stable K V ∧
      ∀ g, Support K R g → Support K V g ∧ (∀ x ∈ K, g x = R x → V x = R x) := by
  obtain ⟨w,hw,hg,hl⟩ := supporting_limit hk hm hr hu
  have a : Support K R (average F w) := ⟨hg,fun _ hx => average_le hw hm hx,hl⟩
  obtain ⟨s,V,hV,hc,ha,he,hs⟩ := a.delete hk hm
  refine ⟨s,V,hV,hc,hs,?_⟩
  intro g b
  rw [unique_low_codimension a b hd]
  exact ⟨ha,he⟩

end TangentChains.LimitRank
