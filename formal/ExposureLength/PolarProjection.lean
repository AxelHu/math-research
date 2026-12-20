import ExposureLength.FacePolar

/-! The auxiliary inequalities after finite elimination can be
arbitrarily numerous. They are only used to extract a zero in the
polar. The original inequalities are retained for counting. -/

noncomputable section
namespace TangentChains.Depth

open Reduction Sections
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {h : E →ₗ[ℝ] ℝ}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

theorem projected_zero [Fintype ι] (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hh : h ∈ DualFace K R) (he : Representatives K R h)
    (hu : UnboundedRatio K R h) (hr : ∀ p ∈ K, 0 ≤ R p) :
    ∃ x ∈ polar K R, h x = 1 ∧ ∀ i, F i x ≤ 0 := by
  let S := (Metric.closedBall (0 : E) 1 ∩ polar K R) ∩ {p | h p = 1}
  have hs : IsCompact S :=
    ((isCompact_closedBall _ _).inter_right (polar_closed K R)).inter_right
      (isClosed_eq h.continuous_of_finiteDimensional continuous_const)
  let A := Finset.univ.image F
  obtain ⟨B,hB⟩ := Elimination.subspace (flat K R) A
  by_contra hn
  have hy (q : E) (hq : q ∈ S) : ∃ i : B, 0 < i.val q := by
    by_contra! hz
    obtain ⟨v,hv,hf⟩ := (hB q 0).mpr fun f hmem => hz ⟨f,hmem⟩
    have hv' : ∀ f ∈ DualFace K R, f v = 0 := hv
    refine hn ⟨q+v,?_,?_,fun i => hf _ (Finset.mem_image_of_mem F (Finset.mem_univ i))⟩
    · intro f hfm
      rw [map_add,hv' f hfm,add_zero]
      exact hq.1.2 _ hfm
    rw [map_add,hv' h hh,add_zero]
    exact hq.2
  obtain ⟨c,hc',hb⟩ := compact_cover hs (fun _ => 1) continuous_const
    (fun i : B => i.val) (fun _ => LinearMap.continuous_of_finiteDimensional _) hy
  obtain ⟨p,hp,hv⟩ := hu c hc'.le
  have ht := lt_of_le_of_lt (mul_nonneg hc'.le (hr _ hp)) hv
  let y := (h p)⁻¹ • p
  have hk : y ∈ K := hc.scale (inv_pos.mpr ht).le hp
  have h1 : h y = 1 := by unfold y; rw [map_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']
  obtain ⟨q,hq,heq⟩ := he y hk
  have hsq : q ∈ S :=
    ⟨⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hq.trans_eq h1),
      fun f hf => (polar_mem (R := R) hk f hf).trans_eq (heq _ hf).symm⟩,
      (heq _ hh).trans h1⟩
  obtain ⟨i,hi⟩ := hb q hsq
  have hf : y - q ∈ flat K R := by
    intro f hfm
    rw [map_sub,heq f hfm,sub_self]
  have hv' : ∀ b ∈ B, b q ≤ (h p)⁻¹ * R p := by
    apply (hB q _).mp
    refine ⟨y-q,hf,?_⟩
    intro f hmem
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hmem
    rw [add_comm,sub_add_cancel]
    unfold y
    rw [map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ((hm _ hp).1 j) (inv_pos.mpr ht).le
  have hlt := hi.trans_le (mul_le_mul_of_nonneg_left (hv' _ i.property) hc'.le)
  rw [mul_left_comm,lt_inv_mul_iff₀ ht,mul_one] at hlt
  exact hv.not_ge hlt.le

end TangentChains.Depth
