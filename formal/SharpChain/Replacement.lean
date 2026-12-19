import SharpChain.Charge

/-! Maximality of one chain pays for both one-sided weights simultaneously. -/

noncomputable section
namespace SharpChain

open scoped Classical

universe u
variable {α : Type u} [PartialOrder α] {K V : Finset α} {x : α}
variable {w : α → ℝ}

/-- `K` is optimal among chains supported in `K ∪ V`. No closure assumption
on this finite set is needed. -/
structure Heaviest (K V : Finset α) (w : α → ℝ) : Prop where
  ordered : LinearSet K
  disjoint : Disjoint K V
  best : ∀ T : Finset α, T ⊆ K ∪ V → LinearSet T → ∑ z ∈ T, w z ≤ ∑ z ∈ K, w z

private theorem join_linear {S T : Finset α} (hS : LinearSet S) (hT : LinearSet T)
    (cross : ∀ x ∈ S, ∀ y ∈ T, x ≤ y ∨ y ≤ x) : LinearSet (S ∪ T) := by
  intro a b ha hb
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · exact hS ha hb
  · exact cross a ha b hb
  · exact (cross b hb a ha).symm
  · exact hT ha hb

private theorem strict_union {S T : Finset α} (hS : LinearSet S) (hT : LinearSet T)
    (cross : ∀ x ∈ S, ∀ y ∈ T, x < y) :
    LinearSet (S ∪ T) ∧ Disjoint S T := by
  refine ⟨join_linear hS hT (fun a ha b hb => Or.inl (cross a ha b hb).le), ?_⟩
  exact Finset.disjoint_left.mpr fun {z} hz hz' => (cross z hz z hz').false

/-- The total weight on a chain that is incomparable with a fixed point. -/
def chainConflict (K : Finset α) (w : α → ℝ) (x : α) : ℝ :=
  ∑ z ∈ K with ¬ z ≤ x ∧ ¬ x ≤ z, w z

namespace Window

variable (wx : Window K x)

/-- Inserting any outside chain lying strictly between the two anchors costs
at most the mass of the original chain inside the conflict interval. -/
theorem splice (hK : Heaviest K V w) (T : Finset α) (hT : T ⊆ V) (hc : LinearSet T)
    (ht : ∀ y ∈ T, wx.lo < y ∧ y < wx.hi) :
    ∑ y ∈ T, w y ≤ chainConflict K w x := by
  let D := fun z => ¬ z ≤ x ∧ ¬ x ≤ z
  let keep := K.filter (fun z => ¬ D z)
  have hsub : keep ⊆ K := Finset.filter_subset _ _
  have hk : LinearSet keep := fun {_ _} hu hv => hK.ordered (hsub hu) (hsub hv)
  have hjoin : LinearSet (keep ∪ T) := by
    refine join_linear hk hc ?_
    intro z hz y hy
    have hzK := hsub hz
    have hne : z ≠ x := fun e => wx.out (e ▸ hzK)
    have hnot : ¬ D z := (Finset.mem_filter.mp hz).2
    by_cases hzx : z ≤ x
    · exact Or.inl ((wx.last hzK (lt_of_le_of_ne hzx hne)).trans (ht y hy).1.le)
    · have hxz : x ≤ z := by
        by_contra h
        exact hnot ⟨hzx, h⟩
      exact Or.inr ((ht y hy).2.le.trans (wx.first hzK (lt_of_le_of_ne hxz hne.symm)))
  have hs : keep ∪ T ⊆ K ∪ V := Finset.union_subset_union hsub hT
  have hd : Disjoint keep T := hK.disjoint.mono hsub hT
  have hle := hK.best _ hs hjoin
  rw [Finset.sum_union hd] at hle
  have hsum : chainConflict K w x + ∑ z ∈ keep, w z = ∑ z ∈ K, w z :=
    Finset.sum_filter_add_sum_filter_not K D w
  rw [← hsum, add_comm (chainConflict K w x)] at hle
  exact le_of_add_le_add_left hle

/-- The two maxima from the lower and upper adjacent ranks are realized
together with the point itself by a single replacement. -/
theorem replacement (hK : Heaviest K V w) (hx : x ∈ V) (r : α → ℕ) :
    w x + wx.down r V w + wx.up r V w ≤ chainConflict K w x := by
  obtain ⟨B, hB, eB, sB⟩ := peak_selection w (wx.downs r V)
  obtain ⟨A, hA, eA, sA⟩ := peak_selection w (wx.ups r V)
  have binfo : ∀ z ∈ B, z ∈ V ∧ wx.lo < z ∧ z < x := by
    intro z hz
    obtain ⟨hz', _, h1, h2⟩ := Finset.mem_filter.mp (hB hz)
    exact ⟨hz', h2, h1⟩
  have ainfo : ∀ z ∈ A, z ∈ V ∧ x < z ∧ z < wx.hi := by
    intro z hz
    obtain ⟨hz', _, h1, h2⟩ := Finset.mem_filter.mp (hA hz)
    exact ⟨hz', h1, h2⟩
  have hb : LinearSet B := fun {_ _} hi hj => Or.inl (eB hi hj).le
  have ha : LinearSet A := fun {_ _} hi hj => Or.inl (eA hi hj).le
  have hc : LinearSet ({x} : Finset α) := by
    intro i j hi hj
    exact Or.inl ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm).le
  have left := strict_union hb hc (by
    intro z hz y hy
    rw [Finset.mem_singleton.mp hy]
    exact (binfo z hz).2.2)
  have right := strict_union left.1 ha (by
    intro z hz y hy
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (binfo z hz).2.2.trans (ainfo y hy).2.1
    · rw [Finset.mem_singleton.mp hz]
      exact (ainfo y hy).2.1)
  have hinfo : ∀ z ∈ (B ∪ {x}) ∪ A, z ∈ V ∧ wx.lo < z ∧ z < wx.hi := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨hz', h1, h2⟩ := binfo z hz
        exact ⟨hz', h1, h2.trans wx.above⟩
      · rw [Finset.mem_singleton.mp hz]
        exact ⟨hx, wx.below, wx.above⟩
    · obtain ⟨hz', h1, h2⟩ := ainfo z hz
      exact ⟨hz', wx.below.trans h1, h2⟩
  have h := wx.splice hK _ (fun {z} hz => (hinfo z hz).1) right.1 (fun z hz => (hinfo z hz).2)
  rw [Finset.sum_union right.2, Finset.sum_union left.2, Finset.sum_singleton,
    sA, sB, add_comm _ (w x)] at h
  exact h

end Window
end SharpChain
