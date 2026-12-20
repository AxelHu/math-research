import SharpChain.ProfileProgram

/-! Recursive decomposition at actual lattice cuts. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
open SharpChain.Separation

universe u
variable {α : Type u} [Lattice α] {r : α → ℕ} {w : α → ℝ} {W : ℕ → ℕ}
    {S : Finset α} {a b : α}

omit [Lattice α] in
theorem level_card_mono {T : Finset α} (hs : T ⊆ S) (r : α → ℕ) (i : ℕ) :
    (level T r i).card ≤ (level S r i).card := by
  apply Finset.card_le_card
  intro x hx
  exact mem_level.mpr ⟨hs (mem_level.mp hx).1, (mem_level.mp hx).2⟩

/-- Each recursive call is made in the original lattice with the same
rank and weight functions. Only the interval and support change. -/
theorem interval_score (hr : StrictMono r) (hw : ∀ x, 0 ≤ w x)
    (hW : ∀ j, 9600 ≤ W j) (d : ℕ) (hd : 2 ≤ d)
    (hab : a ≤ b) (he : r b - r a = d)
    (hs : ∀ x ∈ S, x ∈ Set.Icc a b)
    (hl : ∀ j, r a < j → j < r b → (level S r j).card ≤ W j)
    (hm : ∀ x ∈ S, chainConflict S w x < 1) :
    ScoreLE S w (value W (r b) - value W (r a)) := by
  induction d using Nat.strong_induction_on generalizing a b S with
  | h d ih =>
    by_cases h2 : d = 2
    · have hn : 1 ≤ W (r a+1) := le_trans (by decide : 1 ≤ 9600) (hW _)
      refine score_mono (span_two hr hs (by omega) hw hn (hl _ (by omega) (by omega))) ?_
      rw [show r b = r a + 2 by omega]
      exact le_sub_iff_add_le'.mpr (val_two W (r a))
    by_cases h3 : d = 3
    · refine score_mono (span_three hr hab hs (by omega) hw) ?_
      rw [show r b = r a + 3 by omega]
      exact le_sub_iff_add_le'.mpr (val_three W (r a))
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
        (fun j hj h' => (level_card_mono hA _ _).trans (hl j hj (by omega)))
        (fun t ht => (chainConflict_mono hA (fun y _ => hw y) t).trans_lt (hm t (hA ht)))
      have hb := ih (r b-r z) (by omega) (by omega) hzb rfl
        (fun t ht => ⟨hbu t ht,(hs _ (hB ht)).2⟩)
        (fun j hj h' => (level_card_mono hB _ _).trans (hl j (by omega) h'))
        (fun t ht => (chainConflict_mono hB (fun y _ => hw y) t).trans_lt (hm t (hB ht)))
      have hu : A ∪ B = S := Finset.filter_union_filter_not_eq (fun t => t ≤ z) S
      have hd' : Disjoint A B := Finset.disjoint_left.mpr fun x hx hy =>
        (Finset.mem_filter.mp hy).2 (hal x hx)
      have H := score_split hd' (fun x hx y hy => (hal x hx).trans (hbu y hy)) ha hb
      rw [hu] at H
      exact score_mono H (by linarith)
    refine score_mono (span_long hr hab hs (by omega) hw hm hc) ?_
    have hf := value_floor (by decide : 1 ≤ 9600) hW (r a) (r b-r a) (by omega)
    rw [show r a + (r b-r a) = r b by omega] at hf
    norm_num only [Nat.cast_ofNat] at hf
    exact hf

/-- The row constraint in interval_score is eliminated by score-preserving
deletions. -/
theorem profile_score (hr : StrictMono r) (hw : ∀ x, 0 ≤ w x)
    (hW : ∀ j, 9600 ≤ W j) (hab : a ≤ b) (hd : 2 ≤ r b-r a)
    (hs : ∀ x ∈ S, x ∈ Set.Icc a b)
    (hl : ∀ j, r a < j → j < r b → (level S r j).card ≤ W j) :
    ScoreLE S w (value W (r b) - value W (r a)) := by
  apply prune hw
  intro U hu hm
  exact interval_score hr hw hW _ hd hab rfl (fun x hx => hs x (hu hx))
    (fun j hj h' => (level_card_mono hu r j).trans (hl _ hj h')) hm

end SharpChain.Profile
