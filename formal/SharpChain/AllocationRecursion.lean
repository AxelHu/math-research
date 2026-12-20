import SharpChain.AllocationShort

/-! Associate a numerical allocation to any pruned support, using only
the capacities at ranks strictly inside its current interval. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
variable {α : Type*} [Lattice α] {r : α → ℕ} {w : α → ℝ} {W : ℕ → ℕ}
    {S : Finset α} {a b : α} {k q : ℕ}

theorem allocation_interval (H : Settings k q) (hr : StrictMono r)
    (hw : ∀ x, 0 ≤ w x) (d : ℕ) (hd : 2 ≤ d)
    (hab : a ≤ b) (he : r b - r a = d)
    (hs : ∀ x ∈ S, x ∈ Set.Icc a b)
    (hW : ∀ j, r a < j → j < r b → k ≤ W j)
    (hl : ∀ j, r a < j → j < r b → (level S r j).card ≤ W j)
    (hm : ∀ x ∈ S, chainConflict S w x < 1) :
    CoversScore S w W k q (r a) (r b) := by
  induction d using Nat.strong_induction_on generalizing a b S with
  | h d ih =>
    by_cases h2 : d = 2
    · exact cover_two H hr hw hs (he.trans h2)
        (hW _ (by omega) (by omega)) (hl _ (by omega) (by omega))
    by_cases h3 : d = 3
    · exact cover_three H hr hw hab hs (he.trans h3) W
    by_cases hc : InsideCut S r a b
    · obtain ⟨z,haz,hzb,hz,hz',hcomp⟩ := hc
      let A := S.filter fun t => t ≤ z
      let B := S.filter fun t => ¬ t ≤ z
      have hA : A ⊆ S := Finset.filter_subset _ _
      have hB : B ⊆ S := Finset.filter_subset _ _
      have hal (t) (ht : t ∈ A) : t ≤ z := (Finset.mem_filter.mp ht).2
      have hbu (t) (ht : t ∈ B) : z ≤ t :=
        (hcomp t (hB ht)).resolve_right (Finset.mem_filter.mp ht).2
      have ha := ih (r z-r a) (by omega) (by omega) haz rfl
        (fun t ht => ⟨(hs _ (hA ht)).1,hal t ht⟩)
        (fun j hj h' => hW j hj (by omega))
        (fun j hj h' => (level_card_mono hA _ _).trans (hl j hj (by omega)))
        (fun t ht => (chainConflict_mono hA (fun y _ => hw y) t).trans_lt (hm t (hA ht)))
      have hb := ih (r b-r z) (by omega) (by omega) hzb rfl
        (fun t ht => ⟨hbu t ht,(hs _ (hB ht)).2⟩)
        (fun j hj h' => hW j (by omega) h')
        (fun j hj h' => (level_card_mono hB _ _).trans (hl j (by omega) h'))
        (fun t ht => (chainConflict_mono hB (fun y _ => hw y) t).trans_lt (hm t (hB ht)))
      have hu : A ∪ B = S := Finset.filter_union_filter_not_eq (fun t => t ≤ z) S
      have hd' : Disjoint A B := Finset.disjoint_left.mpr fun x hx hy =>
        (Finset.mem_filter.mp hy).2 (hal x hx)
      have hh := ha.append hb hd' (fun x hx y hy => (hal x hx).trans (hbu y hy))
      rwa [hu] at hh
    have hh := span_long hr hab hs (by omega) hw hm hc
    rw [he] at hh
    rw [show r b = r a + d by omega] at hW ⊢
    exact cover_long H (by omega : 4 ≤ d) hW hh

end SharpChain.Profile
