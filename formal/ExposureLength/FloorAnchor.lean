import ExposureLength.FloorIndependent

/-! A nonzero ordinary minorant can be retained by one independent
sublist. It need not share any contact with the original maximum. -/

noncomputable section
namespace TangentChains.Minorants

open Reduction Deletion LimitRank Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable {ι : Type*} [Fintype ι] {F : ι → E →ₗ[ℝ] ℝ}
    {a b : ι → ℝ} {s : Finset ι}

variable [FiniteDimensional ℝ E]

theorem positive_anchor (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hg : ∀ y ∈ K, 0 ≤ g y) (hle : ∀ y ∈ K, g y ≤ R y)
    (hp : ∃ x ∈ K, 0 < g x) :
    ∃ s : Finset ι, Anchor K F R s ∧
      ∀ x ∈ K, ∀ c, (∀ i ∈ s, F i x ≤ c) → g x ≤ c := by
  have hr (x) (hx : x ∈ K) := (hg x hx).trans (hle x hx)
  obtain ⟨s,hcover,hpriv⟩ := minimal_majorant hm hle
  let G (j : s) := F j
  have hh (x) (hx : x ∈ K) : ∃ i : s, 0 ≤ (G i + (-g)) x := by
    obtain ⟨i,hi⟩ := hcover x hx
    exact ⟨i,by rw [LinearMap.add_apply,LinearMap.neg_apply,← sub_eq_add_neg]; exact sub_nonneg.mpr hi⟩
  obtain ⟨a,ha,hs⟩ := multiplier hk (fun i : s => G i + (-g)) hh
  have hma (x) (hx : x ∈ K) : g x ≤ average G a x := by
    have h0 := hs x hx
    simp only [LinearMap.add_apply,LinearMap.neg_apply,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,ha.2,one_mul] at h0
    rw [← sub_eq_add_neg,sub_nonneg] at h0
    simpa only [average_eval] using h0
  have hpos := hpriv.weights_pos ha hma
  have hf (x) (hx : x ∈ K) (j : s) : G j x ≤ R x := (hm _ hx).1 _
  have hn : average G a ∈ DualFace K R := by
    intro x hx
    have hb := (hg x hx).trans (hma x hx)
    exact ⟨hb,fun h0 => le_antisymm ((mean_le ha (hf _ hx)).trans_eq h0) hb⟩
  have hstrong (x) (hx : x ∈ K) (c) (hh' : ∀ j ∈ s, F j x ≤ c) : g x ≤ c :=
    (hma x hx).trans (mean_le ha (fun j : s => hh' _ j.property))
  refine ⟨s,⟨?_,?_,?_,?_⟩,hstrong⟩
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro x hx
    exact (mean_contact ha (hf x hx.1)
      (((hn x hx.1).2 hx.2).trans hx.2.symm) (hpos ⟨i,hi⟩)).trans hx.2
  · exact rank_joint (hpriv.independent ha hma hg hp)
      (fun j => ⟨j,j.property,rfl⟩) (by rw [Fintype.card_coe])
  · intro i hi
    exact mean_signed (F := G) ha hf hr hn (hpos ⟨i,hi⟩)
  intro x hx hu
  have hb (j : s) : G j x ≤ 0 := hu _ j.property
  have hz := le_antisymm (mean_le ha hb) (hn x hx).1
  exact joint_iff.mpr fun i hi => mean_contact (F := G) ha hb hz (hpos ⟨i,hi⟩)

end TangentChains.Minorants
