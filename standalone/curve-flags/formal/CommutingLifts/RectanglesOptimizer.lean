module
public import CommutingLifts.RectanglesTable

/-!
# A minimizing transport table with decreasing column prefixes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Rectangles

open Finset

variable {r c : ℕ}

/-- An integral version of the lexicographic exchange. Larger column indices
are charged more for placing a unit in an earlier row. -/
def penalty (M : Table r c) : ℤ :=
  weighted M (fun i j => ((r : ℤ) - i.val) * j.val)

theorem penalty_nonneg (M : Table r c) (h : positive M) : 0 ≤ penalty M := by
  apply weighted_nonneg M _ h
  intro i j
  exact mul_nonneg (by omega) (by omega)

def switch (M : Table r c) (i k : Fin r) (u v : Fin c) : Table r c :=
  transfer (transfer M k i u) i k v

theorem improve (M : Table r c) {i k : Fin r} {u v : Fin c} (hm : positive M)
    (hik : i < k) (huv : u < v) (hu : M i u < M k u) (hv : M k v < M i v) :
    positive (switch M i k u v) ∧ row (switch M i k u v) = row M ∧
    col (switch M i k u v) = col M ∧ cost2 (switch M i k u v) ≤ cost2 M ∧
    penalty (switch M i k u v) < penalty M := by
  have hv' : transfer M k i u k v < transfer M k i u i v := by
    rwa [unchanged M k i k u v huv.ne', unchanged M k i i u v huv.ne']
  unfold switch
  refine ⟨positive_transfer _ (positive_transfer M hm hu) hv', ?_, ?_,
    (cost2_transfer _ hv').trans (cost2_transfer M hu), ?_⟩
  · funext p
    rw [row_transfer, row_transfer]
    ring
  · rw [col_transfer, col_transfer]
  · unfold penalty
    rw [weighted_transfer, weighted_transfer]
    have hi : (0 : ℤ) < (k.val : ℤ) - i.val := by omega
    have hj : (0 : ℤ) < (v.val : ℤ) - u.val := by omega
    nlinarith [mul_pos hi hj]

/-- The initial columns form a partition, with the order of columns fixed. -/
def front (M : Table r c) (t : ℕ) (i : Fin r) : ℤ :=
  ∑ j : Fin c with j.val < t, M i j

theorem decreasing_front {M : Table r c} (hm : positive M) (hr : Antitone (row M))
    (hmin : ∀ A : Table r c, positive A → row A = row M → col A = col M →
      cost2 A ≤ cost2 M → penalty M ≤ penalty A) (t : ℕ) : Antitone (front M t) := by
  intro i k hik
  by_contra! h
  have hi : i < k := lt_of_le_of_ne hik (by rintro rfl; exact (lt_irrefl _ h))
  unfold front at h
  have tail : (∑ j : Fin c with ¬ j.val < t, M k j) <
      ∑ j : Fin c with ¬ j.val < t, M i j := by
    have hk := hr hik
    unfold row at hk
    rw [← sum_filter_add_sum_filter_not univ (fun j : Fin c => j.val < t) (M k),
        ← sum_filter_add_sum_filter_not univ (fun j : Fin c => j.val < t) (M i)] at hk
    linarith
  obtain ⟨u, hu, hu'⟩ := exists_lt_of_sum_lt h
  obtain ⟨v, hv, hv'⟩ := exists_lt_of_sum_lt tail
  have huv : u < v := by
    have := (mem_filter.mp hu).2
    have := (mem_filter.mp hv).2
    omega
  obtain ⟨ha, hb, hc, hd, he⟩ := improve M hm hi huv hu' hv'
  exact (not_lt_of_ge (hmin _ ha hb hc hd)) he


theorem attain {T : Type*} (P : T → Prop) (w : T → ℤ)
    (h : ∃ t, P t) (hw : ∀ t, P t → 0 ≤ w t) :
    ∃ t, P t ∧ ∀ u, P u → w t ≤ w u := by
  classical
  let S : ℕ → Prop := fun n => ∃ t, P t ∧ (w t).toNat = n
  have hs : ∃ n, S n := by
    obtain ⟨t, ht⟩ := h
    exact ⟨_, t, ht, rfl⟩
  obtain ⟨t, ht, he⟩ := Nat.find_spec hs
  refine ⟨t, ht, ?_⟩
  intro u hu
  have hl : (w t).toNat ≤ (w u).toNat :=
    he ▸ Nat.find_min' hs (show S (w u).toNat from ⟨u, hu, rfl⟩)
  have := hw u hu
  omega

theorem optimal_prefixes (M : Table r c) (hm : positive M) (hr : Antitone (row M)) :
    ∃ A : Table r c, positive A ∧ row A = row M ∧ col A = col M ∧
      (∀ B : Table r c, positive B → row B = row M → col B = col M → cost2 A ≤ cost2 B) ∧
      ∀ t, Antitone (front A t) := by
  let good : Table r c → Prop := fun B => positive B ∧ row B = row M ∧ col B = col M
  obtain ⟨Z, hz, hmin⟩ := attain good cost2 ⟨M, hm, rfl, rfl⟩ (fun B _ => cost2_nonneg B)
  obtain ⟨A, ⟨ha, hlow⟩, hp⟩ := attain (fun B => good B ∧ cost2 B ≤ cost2 Z) penalty
    ⟨Z, hz, le_rfl⟩ (fun B h => penalty_nonneg B h.1.1)
  refine ⟨A, ha.1, ha.2.1, ha.2.2, fun B hb hr hc => hlow.trans (hmin B ⟨hb, hr, hc⟩), ?_⟩
  apply decreasing_front ha.1 (by rw [ha.2.1]; exact hr)
  intro B hb hr hc hd
  exact hp B ⟨⟨hb, hr.trans ha.2.1, hc.trans ha.2.2⟩, hd.trans hlow⟩

end Rectangles

end
end CommutingLifts
