import ExposureLength.PriceStep

/-! A discarded column has a strictly negative entry at the
pivot witness. Every other unprocessed row is zero there. This
leaves room for at most one extra loss in a pivot step. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

theorem Budget.lost (b : Budget C S U D W F h r)
    {v : E} (hp : Private F S C p v) (hs : p ∈ S)
    (hi' : i ≠ p) (hx : Private F S C i x) (he : F i (pivotMove F p v x) ≤ 0) :
    v ∈ W ∧ F i v < 0 ∧ ∀ j ∈ S, j ≠ p → j ≠ i → F j v = 0 := by
  have hpx := hx.2.2 p hs hi'.symm
  have ht := pivotRate_nonneg hp hpx
  have hv := b.ops.move hx.1 hp.1 ht
  have hzero : pivotMove F p v x ∈ U := by
    refine b.kernel _ hv ?_
    intro j hj
    by_cases hij : j = i
    · exact hij.symm ▸ he
    exact pivotMove_le hp hpx hj (hx.2.2 j hj hij)
  have hneg : pivotRate F p v x * F i v < 0 := by
    unfold pivotMove at he
    rw [map_add,map_smul,smul_eq_mul] at he
    linarith only [he,hx.2.1]
  have hpos := ht.lt_of_ne fun e => hneg.ne (by rw [← e,zero_mul])
  have hlow : F i v < 0 := lt_of_not_ge fun h => hneg.not_ge (mul_nonneg ht h)
  refine ⟨b.hit _ hx.1 _ hp.1 _ hpos hzero,hlow,?_⟩
  intro j hj hjp hji
  have hz := b.vanish j hj _ hzero
  unfold pivotMove at hz
  rw [map_add,map_smul,smul_eq_mul] at hz
  apply le_antisymm (hp.2.2 j hj hjp)
  by_contra! hn
  exact (add_neg_of_nonpos_of_neg (hx.2.2 j hj hji) (mul_neg_of_pos_of_neg hpos hn)).ne hz

def remain (S : Finset ι) (F : ι → E →ₗ[ℝ] ℝ) (p : ι) (z : ι → E) :=
  (S.erase p).filter (fun i => 0 < F i (pivotMove F p (z p) (z i)))

theorem Budget.loss_bound (b : Budget C S U D W F h r)
    (hp : p ∈ S) (hz : ∀ j ∈ S, Private F S C j (z j)) :
    (S.erase p).card ≤ (remain S F p z).card ∨
      ((S.erase p).card ≤ (remain S F p z).card + 1 ∧ z p ∈ W) := by
  let A := S.erase p
  let T := remain S F p z
  have hh (i) (hi : i ∈ A) (hin : i ∉ T) :
      z p ∈ W ∧ F i (z p) < 0 ∧ ∀ j ∈ S, j ≠ p → j ≠ i → F j (z p) = 0 := by
    obtain ⟨hi',hs⟩ := Finset.mem_erase.mp hi
    exact b.lost (hz p hp) hp hi' (hz _ hs)
      (le_of_not_gt fun h => hin (Finset.mem_filter.mpr ⟨hi,h⟩))
  by_cases hall : A ⊆ T
  · exact Or.inl (Finset.card_le_card hall)
  obtain ⟨i,hi,hin⟩ := Finset.not_subset.mp hall
  obtain ⟨hw,_,he⟩ := hh i hi hin
  have hsub : A ⊆ insert i T := by
    intro j hj
    by_cases e : j = i
    · exact Finset.mem_insert.mpr (Or.inl e)
    refine Finset.mem_insert.mpr (Or.inr ?_)
    by_contra hn
    obtain ⟨hjp,hjs⟩ := Finset.mem_erase.mp hj
    exact (hh j hj hn).2.1.ne (he j hjs hjp e)
  exact Or.inr ⟨(Finset.card_le_card hsub).trans (Finset.card_insert_le _ _),hw⟩

end TangentChains.Deletion
