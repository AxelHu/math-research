import SharpChain.AllocationTrim

/-! A finite set of feasible scores for the joint problem. Positivity
and attainment follow from an explicit feasible baseline allocation. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
open SharpChain.Separation

variable {k q n i j d c : ℕ} {W W' : ℕ → ℕ} {s : ℝ}

theorem Allocation.map (h : Allocation W k i j c s)
    (hw : ∀ l, i < l → l < j → W l ≤ W' l) : Allocation W' k i j c s := by
  induction h with
  | empty => exact .empty
  | @two j c s m h hm hW ih =>
    have hs := h.span
    exact .two (ih fun l hl h' => hw l hl (by omega)) hm
      (hW.trans (hw (j+1) (by omega) (by omega)))
  | three _ ih => exact .three (ih fun l hl h' => hw l hl (by omega))

/-- A finite (possibly redundant) list containing every relevant pair of
point count and score. Truncation in the endpoint suffices. -/
theorem candidates (W : ℕ → ℕ) (k i D : ℕ) :
    ∃ F : Finset (ℕ × ℝ), ∀ j c s, j ≤ D → Allocation W k i j c s → (c,s) ∈ F := by
  induction D with
  | zero =>
    refine ⟨{(0,0)},?_⟩
    intro j c s hj h
    cases h with
    | empty => simp
    | two => omega
    | three => omega
  | succ D ih =>
    obtain ⟨F,hF⟩ := ih
    let U := F ×ˢ Finset.range (W D+1)
    let G := U.image fun p => (p.1.1+p.2,p.1.2+unitValue p.2)
    let J := F.image fun p => (p.1+42,p.2+200/189)
    refine ⟨F ∪ insert (0,0) (G ∪ J),?_⟩
    intro j c s hj h
    by_cases hl : j ≤ D
    · exact Finset.mem_union_left _ (hF _ _ _ hl h)
    refine Finset.mem_union_right _ ?_
    cases h with
    | empty => exact Finset.mem_insert_self _ _
    | @two j c s m h _ hw =>
      rw [show j+1 = D by omega] at hw
      refine Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨((c,s),m),?_,rfl⟩))
      exact Finset.mem_product.mpr ⟨hF _ _ _ (by omega) h, Finset.mem_range.mpr (by omega)⟩
    | @three j c s h =>
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(c,s),hF _ _ _ (by omega) h,rfl⟩))

def feasible (W : ℕ → ℕ) (k d n : ℕ) : Set ℝ :=
  {s | ∃ c ≤ n, Allocation W k 0 d c s}

theorem allocation_maximum (H : Settings k q) (hd : 2 ≤ d)
    (hW : ∀ i, 1 ≤ i → i < d → k ≤ W i) (hn : baseCost q d ≤ n) :
    ∃ D, IsGreatest (feasible W k d n) D ∧ 0 < D := by
  let V := fun i => max k (W i)
  have hp := base_allocation (W := V) (fun _ => le_max_left _ _) 0 d hd
  rw [Nat.zero_add] at hp
  have hh := hp.map (W' := W) (fun i hi hi' => max_le (hW _ hi hi') le_rfl)
  obtain ⟨F,hF⟩ := candidates W k 0 d
  let G := F.filter fun p => p.1 ≤ n ∧ Allocation W k 0 d p.1 p.2
  have hmem (c s) (hc : c ≤ n) (ha : Allocation W k 0 d c s) :
      (c,s) ∈ G := Finset.mem_filter.mpr ⟨hF _ _ _ le_rfl ha,hc,ha⟩
  have hb := hmem _ _ ((base_mono H.order d).trans hn) hh
  obtain ⟨⟨c,s⟩,hg,hm⟩ := G.exists_max_image Prod.snd ⟨_,hb⟩
  obtain ⟨hc,ha⟩ := (Finset.mem_filter.mp hg).2
  refine ⟨s,⟨⟨c,hc,ha⟩,?_⟩,?_⟩
  · rintro t ⟨a,hc',ht⟩
    exact hm _ (hmem _ _ hc' ht)
  refine lt_of_lt_of_le ?_ (hm _ hb)
  change 0 < Path.sharp d - (singleCount d:ℝ)/k
  have hk := H.large
  rw [← uniform_value (show 4 ≤ k by omega) hd]
  exact value_pos (fun _ => hk) d hd

end SharpChain.Profile
