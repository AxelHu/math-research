import ExposureLength.LocalCost

/-! A local density condition. Only exposed faces of the tangent
at the chosen base point enter the transfer of strict signs. -/

noncomputable section
namespace TangentChains.Length

open Reduction Depth
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {p x : E} {h q : E →ₗ[ℝ] ℝ}
    {F : ι → E →ₗ[ℝ] ℝ}

def ExposedDenseAt (K : Set E) (p : E) : Prop :=
  ∀ q ∈ DualPos (tangent K p), ¬cut (tangent K p) q ⊆ axis (tangent K p) →
    cut (tangent K p) q ⊆ closure (radial K p ∩ cut (tangent K p) q)

def ExposedDense (K : Set E) : Prop :=
  ∀ p ∈ K, p ≠ 0 → ExposedDenseAt K p

theorem dense_of_no_defect (hd : ¬Defect K 2) : ExposedDense K := by
  intro p hpk hp q hq hout
  by_cases hv : ∃ x ∈ tangent K p, 0 < q x
  · by_contra hn
    have hs : Steps (tangent K p) (cut (tangent K p) q) 1 :=
      Steps.next ⟨q,hq,rfl,hv⟩ (Steps.stop _)
    exact hd ⟨p,hpk,hp,_,1,hs,hout,hn,by unfold extra; split <;> decide⟩
  push Not at hv
  have he : cut (tangent K p) q = tangent K p :=
    Set.Subset.antisymm (fun _ hx => hx.1)
      (fun z hz => ⟨hz,le_antisymm (hv _ hz) (hq _ hz)⟩)
  rw [he,Set.inter_eq_self_of_subset_left (show radial K p ⊆ tangent K p from subset_closure)]
  exact Set.Subset.refl _

variable [FiniteDimensional ℝ E]

theorem dense_of_two (hc : ConeHyp K) (hd : DominationFor K (Fin 2)) : ExposedDense K :=
  dense_of_no_defect ((length_criterion hc).mp hd)

theorem transfer_at [Fintype ι] (hc : ConeHyp K) (hd : ExposedDenseAt K p)
    (hp : p ∈ zeros K R) (he : DualPos (tangent K p) = DualFace K R)
    (hx : x ∈ polar K R) (hh : h ∈ DualFace K R) (hv : 0 < h x)
    (hq : q ∈ DualFace K R) (hxq : q x = 0)
    (hz : ∀ k ∈ zeros K R, ∀ i, F i k = 0) (hf : ∀ i, F i x < 0) :
    ∃ k ∈ K, 0 < h k ∧ q k = 0 ∧ ∀ i, F i k < 0 := by
  rw [← tangent_of_normal hc he] at hx
  have hm : x ∈ cut (tangent K p) q := ⟨hx,hxq⟩
  have he' := he.ge hq
  have hout : ¬cut (tangent K p) q ⊆ axis (tangent K p) :=
    fun hg => hv.ne' (zero_axis (he.ge hh) (hg hm))
  have hy := hd q he' hout hm
  let U := {y : E | 0 < h y} ∩ {y : E | ∀ i, F i y < 0}
  have ho : IsOpen U := by
    refine IsOpen.inter (isOpen_lt continuous_const h.continuous_of_finiteDimensional) ?_
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (F i).continuous_of_finiteDimensional continuous_const
  obtain ⟨y,⟨hyh,hyf⟩,hym⟩ := mem_closure_iff.mp hy U ho ⟨hv,hf⟩
  obtain ⟨k,hk,t,rfl⟩ := radial_restrict (cut_region (tangent_region hc p) q)
    (cut_axis he' (tangent_axis hc p)) hym
  refine ⟨k,hk.1,?_,hk.2.2,?_⟩
  · simpa only [Set.mem_setOf_eq,map_add,map_smul,(hh _ hp.1).2 hp.2,smul_zero,add_zero] using hyh
  intro i
  simpa only [map_add,map_smul,hz p hp i,smul_zero,add_zero] using hyf i

end TangentChains.Length
