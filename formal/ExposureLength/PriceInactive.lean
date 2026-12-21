import ExposureLength.PriceTranslate

/-! Each essential inactive cut has its own boundary contact.
Any competing finite description must give distinct rows at these
contacts, even when the cone has empty interior in the ambient space. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

variable {κ : Type*} {L : κ → E →ₗ[ℝ] ℝ} {y : E}

theorem boundary_point (hc : PositiveOperations C) (hy : y ∈ C)
    (hn : ∀ j, F j y < 0) (hx : x ∈ C) (hp : 0 < F i x)
    (hrest : ∀ j, j ≠ i → F j x ≤ 0) :
    ∃ z ∈ C, F i z = 0 ∧ ∀ j, j ≠ i → F j z < 0 := by
  let t := F i x / (-F i y)
  have ht := div_pos hp (neg_pos.mpr (hn i))
  refine ⟨x+t • y,hc.move hx hy ht.le,?_,?_⟩
  · rw [map_add,map_smul,smul_eq_mul]
    have he : t * (-F i y) = F i x := div_mul_cancel₀ _ (neg_pos.mpr (hn i)).ne'
    linarith only [he]
  intro j hj
  rw [map_add,map_smul,smul_eq_mul]
  exact add_neg_of_nonpos_of_neg (hrest j hj) (mul_neg_of_pos_of_neg ht (hn j))

theorem matching_index [Finite κ] (hc : PositiveOperations C)
    (he : ∀ x ∈ C, (∀ i, F i x ≤ 0) ↔ ∀ j, L j x ≤ 0)
    (hx : x ∈ C) (hp : 0 < F i x) (hy : y ∈ C) (hz : F i y = 0)
    (hr : ∀ j, j ≠ i → F j y < 0) :
    ∃ j, L j y = 0 ∧ 0 < L j x := by
  have hrest (j) : F j y ≤ 0 := by
    by_cases h : j = i
    · exact h.symm ▸ hz.le
    exact (hr j h).le
  apply shift ((he _ hy).mp hrest)
  intro t ht
  by_contra! hn
  have hm := (he _ (hc.move hx hy ht)).mpr hn i
  rw [map_add,map_smul,hz,smul_zero,add_zero] at hm
  exact hp.not_ge hm

theorem inactive_count [Fintype ι] [Fintype κ] (hc : PositiveOperations C)
    (he : ∀ x ∈ C, (∀ i, F i x ≤ 0) ↔ ∀ j, L j x ≤ 0)
    (hy : y ∈ C) (hn : ∀ j, F j y < 0)
    (hw : ∀ i, ∃ x ∈ C, 0 < F i x ∧ ∀ j, j ≠ i → F j x ≤ 0) :
    Fintype.card ι ≤ Fintype.card κ := by
  choose x hx hp hr using hw
  choose z hz hzero hneg using fun i => boundary_point hc hy hn (hx i) (hp i) (hr i)
  choose k hk hk' using fun i =>
    matching_index hc he (hx i) (hp i) (hz i) (hzero i) (hneg i)
  apply Fintype.card_le_of_injective k
  intro i j hij
  by_contra hnij
  have hs : z i + z j ∈ C := by simpa using hc.move (hz i) (hz j) (t := 1) one_pos.le
  have ht (l) : F l (z i + z j) < 0 := by
    rw [map_add]
    by_cases h1 : l = i
    · subst l
      simpa only [hzero,zero_add] using hneg j i hnij
    by_cases h2 : l = j
    · subst l
      simpa only [hzero,add_zero] using hneg i j h1
    exact add_neg (hneg i l h1) (hneg j l h2)
  have hu (t : ℝ) (ht : 0 ≤ t) : ∃ l, 0 < F l (x i + t • (z i + z j)) := by
    by_contra! hall
    have hb := (he _ (hc.move (hx i) hs ht)).mp hall (k i)
    rw [map_add,map_smul,map_add,hk i,hij,hk j,add_zero,smul_zero,add_zero,← hij] at hb
    exact (hk' i).not_ge hb
  obtain ⟨l,hl,_⟩ := shift (fun l => (ht l).le) hu
  exact (ht l).ne hl

end TangentChains.Deletion
