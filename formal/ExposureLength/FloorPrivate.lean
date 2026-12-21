import ExposureLength.LimitLaw

/-! Choose a minimal weak cover of one linear form by the original rows.
At the private point for each row every other row lies strictly below
the prescribed minorant. -/

noncomputable section
namespace TangentChains.Minorants

open Reduction Deletion LimitRank Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable {ι : Type*} [Fintype ι] {F : ι → E →ₗ[ℝ] ℝ}
    {a b : ι → ℝ} {s : Finset ι}

def essential (K : Set E) (F : ι → E →ₗ[ℝ] ℝ) (g : E →ₗ[ℝ] ℝ) :=
  ∀ i, ∃ x ∈ K, ∀ j, j ≠ i → F j x < g x

theorem minimal_majorant (hm : MaximumOn K F R) (hle : ∀ x ∈ K, g x ≤ R x) :
    ∃ t : Finset ι, (∀ x ∈ K, ∃ i : t, g x ≤ F i x) ∧
      essential K (fun i : t => F i) g := by
  let A := Finset.univ.powerset.filter (fun t : Finset ι =>
    ∀ x ∈ K, ∃ i ∈ t, g x ≤ F i x)
  have hs : Finset.univ ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := (hm x hx).2
    exact ⟨i,Finset.mem_univ _,(hle x hx).trans_eq hi.symm⟩
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image A Finset.card ⟨_,hs⟩
  have hh := (Finset.mem_filter.mp ht).2
  refine ⟨t,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,he⟩ := hh x hx
    exact ⟨⟨i,hi⟩,he⟩
  intro i
  by_contra! h
  have he : t.erase i.val ∈ A := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),?_⟩
    intro x hx
    obtain ⟨j,hj,hj'⟩ := h x hx
    exact ⟨j,Finset.mem_erase.mpr ⟨fun e => hj (Subtype.ext e),j.property⟩,hj'⟩
  exact (Finset.card_erase_lt_of_mem i.property).not_ge (hmin _ he)

theorem essential.forces (h : essential K F g) (ha : ∀ j, 0 ≤ a j)
    {i} (hi : a i = 0) (he : ∀ x ∈ K, (∑ j, a j) * g x ≤ average F a x) :
    ∀ j, a j = 0 := by
  obtain ⟨x,hx,hpriv⟩ := h i
  have hsum : 0 ≤ ∑ j, a j * (F j x - g x) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,sub_nonneg]
    simpa only [average_eval] using he x hx
  have hn (j) (_ : j ∈ Finset.univ) : a j * (F j x - g x) ≤ 0 := by
    by_cases e : j = i
    · rw [e,hi,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (ha j) (sub_nonpos.mpr (hpriv j e).le)
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hn).mp
    (le_antisymm (Finset.sum_nonpos hn) hsum)
  intro j
  by_cases e : j = i
  · exact e.symm ▸ hi
  exact (mul_eq_zero.mp (hz j (Finset.mem_univ _))).resolve_right
    (sub_neg.mpr (hpriv j e)).ne

theorem essential.weights_pos (h : essential K F g) (ha : a ∈ stdSimplex ℝ ι)
    (he : ∀ x ∈ K, g x ≤ average F a x) (i) : 0 < a i := by
  refine (ha.1 i).lt_of_ne fun h0 => ?_
  have hzero := h.forces ha.1 h0.symm fun x hx => by rw [ha.2,one_mul]; exact he x hx
  exact zero_ne_one ((Finset.sum_eq_zero fun j _ => hzero j).symm.trans ha.2)

end TangentChains.Minorants
