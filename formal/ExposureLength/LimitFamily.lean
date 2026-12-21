import ExposureLength.LimitSection

/-! The union of one independent support list per minorant
costs at most the number of minorants times the codimension
of the common kernel. Repeated supports are allowed. -/

noncomputable section
namespace TangentChains.LimitRank

open Reduction Deletion Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : ι → E →ₗ[ℝ] ℝ} {G : κ → E →ₗ[ℝ] ℝ} {s : Finset ι}

structure Chosen (K : Set E) (R : E → ℝ) (F : ι → E →ₗ[ℝ] ℝ)
    (G : κ → E →ₗ[ℝ] ℝ) (s : Finset ι) : Prop where
  active : s ⊆ live K F R
  price : s.card ≤ Fintype.card κ * (finrank ℝ E - finrank ℝ (jointKernel F s))
  signed : ∀ i ∈ s, boundedBy K R (-F i)
  capture : ∀ x ∈ K, (∀ i ∈ s, F i x ≤ 0) → x ∈ jointKernel F s
  dominates : ∀ j x, x ∈ K → ∀ c, (∀ i ∈ s, F i x ≤ c) → G j x ≤ c

variable [FiniteDimensional ℝ E]

omit [Fintype κ] in
theorem one_anchor (hk : ConeHyp K) (hm : MaximumOn K F R) (a : Support K R g) :
    ∃ t : Finset ι, Anchor K F R t ∧
      ∀ x ∈ K, ∀ c, (∀ i ∈ t, F i x ≤ c) → g x ≤ c := by
  obtain ⟨w,hw,b,hb⟩ := a.majorant hk hm
  obtain ⟨t,ht,hle⟩ := support_anchor hm a.nonnegative b.normal (mean_hull hw F) b.reaches
  exact ⟨t,ht,fun _ hx _ hf => (hb _ hx).trans (hle _ _ hf)⟩

theorem choose_all (hk : ConeHyp K) (hm : MaximumOn K F R)
    (ha : ∀ j, Support K R (G j)) :
    ∃ s : Finset ι, Chosen K R F G s := by
  choose t ht he using fun j => one_anchor hk hm (ha j)
  let s := Finset.univ.biUnion t
  have hs (j) : t j ⊆ s := fun _ hi =>
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩
  refine ⟨s,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    exact (ht j).active hj
  · rw [← Finset.card_univ]
    apply Finset.card_biUnion_le_card_mul
    intro j _
    have hsub : jointKernel F s ≤ jointKernel F (t j) := fun _ hx =>
      joint_iff.mpr fun _ hi => joint_iff.mp hx _ (hs _ hi)
    have hd := Submodule.finrank_mono hsub
    have hr := (ht j).rank
    omega
  · intro i hi
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    exact (ht j).signed i hj
  · intro x hx hf
    apply joint_iff.mpr
    intro i hi
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hi
    exact joint_iff.mp ((ht j).capture _ hx (fun _ hi => hf _ (hs j hi))) i hj
  exact fun j x hx c hf => he j x hx c fun _ hi => hf _ (hs j hi)

end TangentChains.LimitRank
