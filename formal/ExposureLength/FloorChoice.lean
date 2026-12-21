import ExposureLength.FloorSection

/-! An arbitrary nonnegative minorant may vanish throughout the cone.
Such a minorant requires no rows before choosing the residual cover. -/

noncomputable section
namespace TangentChains.Minorants

open Reduction Deletion LimitRank Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

def Minorant (K : Set E) (R : E → ℝ) (g : E →ₗ[ℝ] ℝ) :=
  ∀ x ∈ K, 0 ≤ g x ∧ g x ≤ R x

theorem Minorant.normal (a : Minorant K R g) : g ∈ DualFace K R := by
  intro x hx
  obtain ⟨hn,hb⟩ := a x hx
  exact ⟨hn,fun h0 => le_antisymm (hb.trans_eq h0) hn⟩

theorem Minorant.controlled (a : Minorant K R g) : g ∈ controlledNormals K R :=
  in_controlledNormals a.normal fun _ hx => (a _ hx).2

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : ι → E →ₗ[ℝ] ℝ} {G : κ → E →ₗ[ℝ] ℝ} {s : Finset ι}

structure Rows (K : Set E) (R : E → ℝ) (F : ι → E →ₗ[ℝ] ℝ)
    (G : κ → E →ₗ[ℝ] ℝ) (s : Finset ι) : Prop where
  active : s ⊆ live K F R
  price : s.card ≤ Fintype.card κ * (finrank ℝ E - finrank ℝ (jointKernel F s))
  signed : ∀ i ∈ s, boundedBy K R (-F i)
  capture : ∀ x ∈ K, (∀ i ∈ s, F i x ≤ 0) → x ∈ jointKernel F s
  dominates : ∀ j x, x ∈ K → ∀ c, 0 ≤ c → (∀ i ∈ s, F i x ≤ c) → G j x ≤ c

variable [FiniteDimensional ℝ E]

omit [Fintype κ] in
theorem one_choice (hk : ConeHyp K) (hm : MaximumOn K F R) (a : Minorant K R g) :
    ∃ t : Finset ι, Anchor K F R t ∧
      ∀ x ∈ K, ∀ c, 0 ≤ c → (∀ i ∈ t, F i x ≤ c) → g x ≤ c := by
  by_cases hp : ∃ x ∈ K, 0 < g x
  · obtain ⟨s,hs,he⟩ := positive_anchor hk hm (fun _ hx => (a _ hx).1)
      (fun _ hx => (a _ hx).2) hp
    exact ⟨s,hs,fun x hx c _ => he x hx c⟩
  push Not at hp
  exact ⟨∅,empty_anchor K F R,fun _ hx _ hc _ => (hp _ hx).trans hc⟩

theorem choose_rows (hk : ConeHyp K) (hm : MaximumOn K F R)
    (ha : ∀ j, Minorant K R (G j)) :
    ∃ s : Finset ι, Rows K R F G s := by
  choose t ht he using fun j => one_choice hk hm (ha j)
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
  exact fun j x hx c hc hf => he j x hx c hc fun _ hi => hf _ (hs j hi)

end TangentChains.Minorants
