import ExposureLength.PriceActive

/-! An undominated linear form supplies a vector outside the cone
on which the retained inequalities are nonpositive. Elimination
keeps this vector positive for the linear form. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

variable [FiniteDimensional ℝ E] {R : E → ℝ}

def boundedBy (K : Set E) (R : E → ℝ) (f : E →ₗ[ℝ] ℝ) :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ K, f x ≤ c * R x

theorem outside_witness [Finite ι] (hr : ∀ x ∈ K, 0 ≤ R x)
    (hu : UnboundedRatio K R h) (hb : ∀ i, boundedBy K R (F i)) :
    ∃ x, 0 < h x ∧ ∀ i, F i x ≤ 0 := by
  by_contra! hn
  obtain ⟨C,hC,he⟩ := margin_of_halfspace (F := F) (h := h) hn K
  unfold boundedBy at hb
  choose c _ hc using hb
  obtain ⟨M,hM⟩ := (Set.finite_range c).bddAbove
  have hm : 0 ≤ max 0 M := le_max_left _ _
  obtain ⟨x,hx,hpos⟩ := hu (C * max 0 M) (mul_nonneg hC.le hm)
  have hpx := (mul_nonneg (mul_nonneg hC.le hm) (hr _ hx)).trans_lt hpos
  obtain ⟨i,hi⟩ := he x hx hpx
  have hc' : c i ≤ max 0 M := (hM (Set.mem_range_self i)).trans (le_max_right _ _)
  rw [mul_assoc] at hpos
  exact hpos.not_ge (hi.trans (mul_le_mul_of_nonneg_left
    ((hc i x hx).trans (mul_le_mul_of_nonneg_right hc' (hr x hx))) hC.le))

def jointKernel (F : ι → E →ₗ[ℝ] ℝ) (S : Finset ι) :=
  (LinearMap.pi fun i : S => F i).ker

omit [FiniteDimensional ℝ E] in
theorem joint_iff : x ∈ jointKernel F S ↔ ∀ i ∈ S, F i x = 0 := by
  rw [jointKernel,LinearMap.mem_ker]
  exact ⟨fun h i hi => congrFun h (⟨i,hi⟩ : S),fun h => funext fun i => h _ i.property⟩

theorem reserve_joint [Finite ι] (hm : MaximumOn K F R) (hr : ∀ x ∈ K, 0 ≤ R x)
    (hu : UnboundedRatio K R h) (hb : ∀ i ∈ S, boundedBy K R (-F i)) :
    ∃ x ∈ jointKernel F S, 0 < h x ∧ ∀ i, F i x ≤ 0 := by
  let G : ι ⊕ S → E →ₗ[ℝ] ℝ := Sum.elim F (fun i => -F i)
  have hg : ∀ i, boundedBy K R (G i) := by
    rintro (i|i)
    · exact ⟨1,one_pos.le,fun _ hx => by rw [one_mul]; exact (hm _ hx).1 i⟩
    exact hb i i.property
  obtain ⟨x,hx,hrest⟩ := outside_witness hr hu hg
  refine ⟨x,joint_iff.mpr ?_,hx,fun i => hrest (Sum.inl i)⟩
  intro i hi
  exact le_antisymm (hrest (Sum.inl i)) (neg_nonpos.mp (hrest (Sum.inr ⟨i,hi⟩)))

end TangentChains.Deletion
