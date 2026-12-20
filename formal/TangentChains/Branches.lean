import TangentChains.CoreLimit

/-! An exact obstruction to a common finite cover. The same fixed
countably infinite set can be prescribed in arbitrary finite pieces,
even with an arbitrary finite lower bound on the size of the core. -/

noncomputable section
namespace TangentChains

open ChainOptima Filter
open scoped Classical

variable {α ι : Type*} {P : Set (Finset α)} {D : Set (α → ℝ)}
    {S : Finset ι} {W : ι → α → ℝ}

def HasBranch (P : Set (Finset α)) (D : Set (α → ℝ)) : Prop :=
  ∃ x : ℕ ↪ α, ∀ I : Finset ℕ, ∀ n : ℕ,
    ∃ T ∈ Cores P D, I.image x ⊆ T ∧ n ≤ T.card

theorem branch_iff (hp : Hereditary P) (hr : Represented D S W)
    (hw : ∀ i, Controlled P (W i)) (hn : ∀ w ∈ D, ∀ x, 0 ≤ w x) :
    HasBranch P D ↔ ¬∃ F, Covers P D F := by
  constructor
  · rintro ⟨x,hx⟩ ⟨F,hf⟩
    obtain ⟨T,⟨w,hd,ht,hpos⟩,_,hc⟩ := hx ∅ (F.card+1)
    have hu : T ⊆ F := fun y hy => hf _ hd _ ht (Finset.mem_filter.mpr ⟨hy,hpos y hy⟩)
    exact (Nat.not_succ_le_self _) (hc.trans (Finset.card_le_card hu))
  intro h
  have he : (Cores P D).Infinite := fun hf => h ((finite_cores_iff hp hn).mp hf)
  let U := he.natEmbedding _
  have hi : Function.Injective (fun j => (U j).val) := Subtype.val_injective.comp U.injective
  obtain ⟨φ,A,_,hl,ha⟩ := infinite_core_limit hp hr hw hn (fun j => (U j).property) hi
  let x : ℕ ↪ α := (ha.natEmbedding A).trans (Function.Embedding.subtype A)
  refine ⟨x,?_⟩
  intro I n
  obtain ⟨G,hG,hc⟩ := ha.exists_subset_card_eq n
  have hx : (↑(I.image x) : Set α) ⊆ A := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact (ha.natEmbedding A j).property
  obtain ⟨j,hj,hj'⟩ := ((hl.contains hx).and (hl.contains hG)).exists
  exact ⟨_,(U (φ j)).property,hj,hc ▸ Finset.card_le_card hj'⟩

theorem summable_branch_iff [Module.Finite ℝ (Submodule.span ℝ D)]
    (hp : Hereditary P) (hs : ∀ w ∈ D, Summable w) (hn : ∀ w ∈ D, ∀ x, 0 ≤ w x) :
    HasBranch P D ↔ ¬∃ F, Covers P D F := by
  obtain ⟨_,_,hr,hw⟩ := finite_generators D (B := Controlled P)
    Controlled.zero (fun w hw => controlled_summable P (hs w hw))
  exact branch_iff hp hr hw hn

end TangentChains
