import SharpChain.Separator
import SharpChain.PairMass

/-! A cut test on two actual levels of a maximum-chain complement. -/

noncomputable section
namespace SharpChain

open scoped Classical

universe u
variable {α : Type u} [PartialOrder α] {K V S A B : Finset α}
    {r : α → ℕ} {w : α → ℝ} {i : ℕ}

theorem chainConflict_union (hd : Disjoint A B) (w : α → ℝ) (x : α) :
    chainConflict (A ∪ B) w x = chainConflict A w x + chainConflict B w x := by
  rw [← sum_miss, Finset.sum_union hd, sum_miss, sum_miss]

theorem chainConflict_mono (hs : A ⊆ B) (hw : ∀ y ∈ B, 0 ≤ w y) (x : α) :
    chainConflict A w x ≤ chainConflict B w x := by
  rw [← sum_miss, ← sum_miss]
  exact Finset.sum_le_sum_of_subset_of_nonneg hs fun y hy _ => miss_nonneg x (hw _ hy)

theorem chainConflict_level (hr : StrictMono r) (hA : ∀ y ∈ A, r y = i)
    (w : α → ℝ) {x : α} (hx : x ∈ A) :
    chainConflict A w x = (∑ y ∈ A, w y) - w x := by
  rw [← sum_miss]
  have h (y : α) (hy : y ∈ A) : miss w x y = w y - if x = y then w x else 0 := by
    by_cases he : x = y
    · subst y
      simp [miss]
    · have hrxy : r x = r y := (hA _ hx).trans (hA _ hy).symm
      have h1 : ¬ x ≤ y := fun hl => (hr (lt_of_le_of_ne hl he)).ne hrxy
      have h2 : ¬ y ≤ x := fun hl => (hr (lt_of_le_of_ne hl (Ne.symm he))).ne hrxy.symm
      simp [miss, h1, h2, he]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib]
  simp [hx]

theorem Heaviest.single_conflict (hK : Heaviest K V w) {x : α} (hx : x ∈ V) :
    w x ≤ chainConflict K w x := by
  let D := fun z => ¬ z ≤ x ∧ ¬ x ≤ z
  let T := K.filter (fun z => ¬ D z)
  have hsub : T ⊆ K := Finset.filter_subset _ _
  have ht (z) (hz : z ∈ T) : z ≤ x ∨ x ≤ z := by
    by_cases h : z ≤ x
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun hn => (Finset.mem_filter.mp hz).2 ⟨h, hn⟩)
  have hc : LinearSet (insert x T) := by
    intro a b ha hb
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact Or.inl le_rfl
      · exact (ht _ hb).symm
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact ht _ ha
    · exact hK.ordered (hsub ha) (hsub hb)
  have h := hK.best _ (Finset.insert_subset (Finset.mem_union_right K hx)
    (hsub.trans Finset.subset_union_left)) hc
  have hn : x ∉ T := fun h => Finset.disjoint_left.mp hK.disjoint (hsub h) hx
  have he : chainConflict K w x + ∑ y ∈ T, w y = ∑ y ∈ K, w y :=
    Finset.sum_filter_add_sum_filter_not K D w
  rw [Finset.sum_insert hn, ← he] at h
  exact le_of_add_le_add_right h

theorem Heaviest.level_slack (hK : Heaviest K V w)
    (hr : StrictMono r) (hA : ∀ y ∈ A, r y = i)
    (hd : Disjoint A B) (hs : A ∪ B ⊆ V)
    (hw : ∀ y ∈ K ∪ V, 0 ≤ w y)
    (hm : ∀ x ∈ K ∪ V, chainConflict (K ∪ V) w x < 1) :
    (∑ y ∈ A, w y) < 1 ∧
      ∀ x ∈ A, chainConflict B w x < 1 - ∑ y ∈ A, w y := by
  have hab : K ∪ (A ∪ B) ⊆ K ∪ V := Finset.union_subset_union (Finset.Subset.refl _) hs
  have hb (x) (hx : x ∈ A) : chainConflict B w x < 1 - ∑ y ∈ A, w y := by
    have hxV := hs (Finset.mem_union_left B hx)
    have hc := (chainConflict_mono hab hw x).trans_lt (hm x (Finset.mem_union_right K hxV))
    rw [chainConflict_union (hK.disjoint.mono_right hs), chainConflict_union hd,
      chainConflict_level hr hA w hx] at hc
    linarith only [hc, hK.single_conflict hxV]
  refine ⟨?_, hb⟩
  by_cases h : A.Nonempty
  · obtain ⟨x,hx⟩ := h
    have hn : 0 ≤ chainConflict B w x :=
      Finset.sum_nonneg fun y hy => hw y (Finset.mem_union_right K
        (hs (Finset.mem_union_right A (Finset.mem_filter.mp hy).1)))
    linarith only [hn, hb x hx]
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
  exact zero_lt_one

end SharpChain

namespace SharpChain

open scoped Classical

universe v
variable {α : Type v} [Lattice α] {K V : Finset α} {w : α → ℝ} {r : α → ℕ}

/-- The only numerical inputs are the row bounds on the actual support
and two tests involving masses and largest atoms on the two levels. -/
theorem Heaviest.separator (hK : Heaviest K V w)
    (hr : StrictMono r) (hw : ∀ y ∈ K ∪ V, 0 ≤ w y)
    (hm : ∀ x ∈ K ∪ V, chainConflict (K ∪ V) w x < 1)
    (i : ℕ)
    (hs : 1 < restWeight w (level V r i) + restWeight w (level V r (i+2)))
    (h : 3 * (1 - levelMass V r w i) < restWeight w (level V r (i+2)) ∨
         3 * (1 - levelMass V r w (i+2)) < restWeight w (level V r i)) :
    ∃ z, r z = i+1 ∧
      (∀ t ∈ level V r i, t ≤ z) ∧ (∀ t ∈ level V r (i+2), z ≤ t) ∧
      ∀ t ∈ K ∪ V, z ≤ t ∨ t ≤ z := by
  have hA : ∀ t ∈ level V r i, r t = i := fun _ ht => (mem_level.mp ht).2
  have hB : ∀ t ∈ level V r (i+2), r t = i+2 := fun _ ht => (mem_level.mp ht).2
  have hsub (j : ℕ) : level V r j ⊆ V := fun _ ht => (mem_level.mp ht).1
  have hd : Disjoint (level V r i) (level V r (i+2)) :=
    Finset.disjoint_left.mpr fun x hx hy => by
      have h1 := hA x hx
      have h2 := hB x hy
      omega
  have huw (j : ℕ) : ∀ t ∈ level V r j, 0 ≤ w t :=
    fun t ht => hw t (Finset.mem_union_right K (hsub j ht))
  have hu := Finset.union_subset (hsub i) (hsub (i+2))
  have hA' := hK.level_slack hr hA hd hu hw hm
  have hB' := hK.level_slack hr hB hd.symm
    (Finset.union_subset (hsub _) (hsub _)) hw hm
  refine two_rank_separator hr hA hB (huw _) (huw _) hA'.1 hB'.1 hA'.2 hB'.2 ?_ hs h
  intro t ht
  rw [← chainConflict_union hd]
  exact (chainConflict_mono (hu.trans Finset.subset_union_right) hw t).trans_lt (hm t ht)

end SharpChain
