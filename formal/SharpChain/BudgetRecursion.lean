import SharpChain.BudgetThree
import SharpChain.BudgetScalar

/-! The score on each interval is bounded by a linear function of the
number of points assigned to it. Every split allocates its cut only once. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
variable {α : Type*} [Lattice α] {r : α → ℕ} {w : α → ℝ} {q : ℕ}
    {S : Finset α} {a b : α}

theorem budget_interval (hr : StrictMono r) (hw : ∀ x, 0 ≤ w x)
    (hq : 19221 ≤ q) (d : ℕ) (hd : 2 ≤ d) (hab : a ≤ b) (he : r b-r a = d)
    (hs : ∀ x ∈ S, x ∈ Set.Icc a b)
    (hm : ∀ x ∈ S, chainConflict S w x < 1) :
    ScoreLE S w (supportBound q d S.card) := by
  induction d using Nat.strong_induction_on generalizing a b S with
  | h d ih =>
    by_cases h2 : d = 2
    · rw [h2]
      have hl : (level S r (r a+1)).card ≤ max 1 S.card :=
        (Finset.card_le_card (show level S r (r a+1) ⊆ S from
          fun _ hx => (mem_level.mp hx).1)).trans (le_max_right _ _)
      exact score_mono (span_two hr hs (he.trans h2) hw (le_max_left _ _) hl) (support_two hq _)
    by_cases h3 : d = 3
    · rw [h3]
      rcases lt_or_ge S.card 42 with hn|hn
      · exact score_mono (span_three_small hr hab hs (he.trans h3) hw hn)
          (support_three_small hq _)
      exact score_mono (span_three hr hab hs (he.trans h3) hw) (support_three hn _)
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
        (fun t ht => (chainConflict_mono hA (fun y _ => hw y) t).trans_lt (hm t (hA ht)))
      have hb := ih (r b-r z) (by omega) (by omega) hzb rfl
        (fun t ht => ⟨hbu t ht,(hs _ (hB ht)).2⟩)
        (fun t ht => (chainConflict_mono hB (fun y _ => hw y) t).trans_lt (hm t (hB ht)))
      have hu : A ∪ B = S := Finset.filter_union_filter_not_eq (fun t => t ≤ z) S
      have hd' : Disjoint A B := Finset.disjoint_left.mpr fun x hx hy =>
        (Finset.mem_filter.mp hy).2 (hal x hx)
      have H := score_split hd' (fun x hx y hy => (hal x hx).trans (hbu y hy)) ha hb
      have hc' := support_add hq (r z-r a) (r b-r z) A.card B.card
      rw [show r z-r a + (r b-r z) = d by omega, ← Finset.card_union_of_disjoint hd',hu] at hc'
      rw [hu] at H
      exact score_mono H hc'
    have h := span_long hr hab hs (by omega) hw hm hc
    rw [he] at h
    exact score_mono h (support_long hq (by omega) _)

theorem budget_score (hr : StrictMono r) (hw : ∀ x, 0 ≤ w x)
    (hq : 19221 ≤ q) (hab : a ≤ b) (hd : 2 ≤ r b-r a)
    (hs : ∀ x ∈ S, x ∈ Set.Icc a b) :
    ScoreLE S w (supportBound q (r b-r a) S.card) := by
  apply prune hw
  intro U hu hm
  exact score_mono (budget_interval hr hw hq _ hd hab rfl (fun x hx => hs x (hu hx)) hm)
    (support_mono (Finset.card_le_card hu) _ _)

end SharpChain.Profile
