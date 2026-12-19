import SharpChain.Optimal
import SharpChain.Threshold

/-! The ordered hypotheses can be produced from a strict rank on a join
semilattice. The finite reduction below also works with the rectangle
restriction alone, for weights on an arbitrary finite subset. -/

noncomputable section
namespace SharpChain

open scoped Classical

universe u
variable {α : Type u}

/-- An ambient join suffices to exclude a rectangle containing an adjacent edge. -/
theorem RectRank.of_sup [SemilatticeSup α] {r : α → ℕ} (hr : StrictMono r) :
    RectRank r := by
  refine ⟨hr, ?_⟩
  intro x y a b hxy h _ hax hyb _ hxb hay hab
  have hlt : x < x ⊔ a := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro e
    exact hax (le_sup_right.trans e.ge)
  have hle : x ⊔ a ≤ y := sup_le hxy.le hay.le
  have he : x ⊔ a = y := by
    by_contra hn
    have hn' := hr (lt_of_le_of_ne hle hn)
    rw [h] at hn'
    exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt (hr hlt))) hn'
  exact hyb (he.ge.trans (sup_le hxb.le hab.le))

variable [PartialOrder α] [OrderBot α] [OrderTop α]

/-- Starting from a support containing the two bounding points, choose an
optimal chain, its outside support, and all the anchors. This single choice
satisfies the replacement inequality pointwise and the exact augmented
graph conclusion simultaneously for all ranks and both thresholds. -/
theorem finite_geometry {r : α → ℕ} (hr : RectRank r)
    (S : Finset α) (hb : ⊥ ∈ S) (ht : ⊤ ∈ S)
    {w : α → ℝ} (hw : ∀ x ∈ S, 0 ≤ w x) :
    ∃ (K V : Finset α) (W : ∀ x ∈ V, Window K x),
      K ∪ V = S ∧ ⊥ ∈ K ∧ ⊤ ∈ K ∧ Heaviest K V w ∧
      (∀ T : Finset α, T ⊆ S → LinearSet T → ∑ z ∈ V, w z ≤ ∑ z ∈ S \ T, w z) ∧
      (∀ x, ∀ hx : x ∈ V, w x + (W x hx).down r V w + (W x hx).up r V w ≤
        chainConflict K w x) ∧
      (∀ (i : ℕ) (a b : ℝ),
        let E := sliceEdge V r w i a b
        let L := sliceLow V r w i a b W
        let U := sliceHigh V r w i a b W
        FourFree (augment E L U) ∧
          missingCount (augment E L U) = missingCount E + (outsideCount L + outsideCount U)) := by
  obtain ⟨K, V, hu, hbK, htK, hK⟩ := exists_heaviest S hb ht hw
  obtain ⟨W, hW⟩ := hK.windows hbK htK hr.strict
  refine ⟨K, V, W, hu, hbK, htK, hK, ?_, hW, ?_⟩
  · intro T hs hc
    rw [← hu] at hs ⊢
    exact hK.least_outside hs hc
  · exact fun i a b => threshold_augmentation W hK.ordered hr i a b w

end SharpChain
