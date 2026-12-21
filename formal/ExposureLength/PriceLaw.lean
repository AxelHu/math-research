import ExposureLength.PriceSupport

/-! Deletion alone preserves a prescribed limiting support,
all its contacts and the entire zero cone at the sharp dimension bound. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

variable [Fintype ι] [FiniteDimensional ℝ E] {R : E → ℝ} {g : E →ₗ[ℝ] ℝ}

theorem support_delete (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) (hg : g ∈ DualFace K R)
    (ha : g ∈ convexHull ℝ (Set.range F)) (hu : ContactLimit K R g) :
    ∃ (s : Finset ι) (V : E → ℝ), Exact K F R s V ∧ priced K R s.card ∧
      (∀ x ∈ K, g x ≤ V x) ∧ (∀ x ∈ K, g x = R x → V x = R x) ∧
      g ∈ DualFace K V ∧ ContactLimit K V g ∧ ¬Stable K V := by
  obtain ⟨q,hq,hn,p,hp,hpos,hz,he⟩ := hu 1 one_pos
  obtain ⟨t,ht,hb⟩ := support_anchor hm hr hg ha ⟨p,hp,hpos,he⟩
  obtain ⟨h,hh,hctrl⟩ := face_gauge K R
  have hratio := hu.unbounded hg hh hctrl
  obtain ⟨s,V,hV,hsub,hc⟩ := anchored_delete ht hk hm hr hh hratio
  have hle : ∀ x ∈ K, g x ≤ V x := fun x hx =>
    hb _ _ (fun i hi => (hV.maximum _ hx).1 ⟨i,hsub hi⟩)
  refine ⟨s,V,hV,hc,hle,fun _ hx => hV.contact hle hx,hV.face_eq.symm ▸ hg,
    hV.limit hle hu,?_⟩
  exact hu.lower hg (fun _ hx => ⟨hle _ hx,(hV.bounds _ hx).2⟩) hV.face_eq.ge

theorem stability_delete (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ x ∈ K, 0 ≤ R x) (hu : ¬Stable K R) :
    ∃ (s : Finset ι) (V : E → ℝ), Exact K F R s V ∧ priced K R s.card ∧ ¬Stable K V := by
  obtain ⟨a,ha,hg,hl⟩ := supporting_limit hk hm hr hu
  obtain ⟨s,V,hV,hc,_,_,_,_,hu'⟩ := support_delete hk hm hr hg (mean_hull ha F) hl
  exact ⟨s,V,hV,hc,hu'⟩

end TangentChains.Deletion
