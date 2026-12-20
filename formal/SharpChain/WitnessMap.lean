import SharpChain.Joined

/-! Transporting a witnessed lower bound through an order embedding.
No linearity is needed in the ambient order. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
variable {α β : Type} [PartialOrder α] [PartialOrder β] {A B : Finset α}
    {w : α → ℝ} {v : β → ℝ} {s : ℝ}

theorem mapped_cross (f : α ↪o β) (hw : ∀ x ∈ A, v (f x) = w x) :
    crossMass (A.map f.toEmbedding) (A.map f.toEmbedding) v = crossMass A A w := by
  rw [crossMass_eq,crossMass_eq]
  simp only [Finset.sum_map]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  change pairTerm v (f x) (f y) = _
  simp only [pairTerm,f.le_iff_le,hw x hx,hw y hy]

theorem mapped_outside (f : α ↪o β) (hw : ∀ x ∈ A, v (f x) = w x)
    (h : ∀ T, LinearSet T → s ≤ ∑ x ∈ A \ T, w x)
    {T : Finset β} (hc : LinearSet T) : s ≤ ∑ z ∈ A.map f.toEmbedding \ T, v z := by
  let U := A.filter fun x => f x ∈ T
  have hU : LinearSet U := by
    intro x y hx hy
    exact (hc (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2).imp
      f.le_iff_le.mp f.le_iff_le.mp
  have he : A.map f.toEmbedding \ T = (A \ U).map f.toEmbedding := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz',hn⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz'
      exact Finset.mem_map.mpr ⟨x,Finset.mem_sdiff.mpr
        ⟨hx,fun h => hn (Finset.mem_filter.mp h).2⟩,rfl⟩
    intro hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨x,ha,rfl⟩,
      fun h => hn (Finset.mem_filter.mpr ⟨ha,h⟩)⟩
  rw [he,Finset.sum_map]
  exact (h U hU).trans_eq (Finset.sum_congr rfl fun x hx =>
    (hw x (Finset.mem_sdiff.mp hx).1).symm)

omit [PartialOrder α] in
theorem split_outside (hd : Disjoint A B) (w : α → ℝ) (T : Finset α) :
    ∑ x ∈ (A ∪ B) \ T, w x = (∑ x ∈ A \ T, w x) + ∑ x ∈ B \ T, w x := by
  have he : (A ∪ B) \ T = (A \ T) ∪ (B \ T) := by
    ext x
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  rw [he,Finset.sum_union (hd.mono Finset.sdiff_subset Finset.sdiff_subset)]

theorem ordered_cross (hd : Disjoint A B) (ho : ∀ x ∈ A, ∀ y ∈ B, x ≤ y) (w : α → ℝ) :
    crossMass (A ∪ B) (A ∪ B) w = crossMass A A w + crossMass B B w := by
  have hz : crossMass A B w = 0 := by
    rw [crossMass_eq]
    exact Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy =>
      if_neg fun h => h.2 (ho x hx y hy)
  rw [crossMass_union hd,crossMass_comm A (A ∪ B),crossMass_union hd,
    crossMass_comm B (A ∪ B),crossMass_union hd,crossMass_comm B A,hz]
  ring

end SharpChain.Profile
