import WeightedSpectrum.AffineWords

/-! A path rises on a high symbol and falls on a low symbol.
Record prefixes end at their first visit to a new minimum.
The decomposition below is a property of every word, with no law
or drift assumption. -/

namespace WeightedSpectrum.Affine
open Letter

def height (w : Word) : ℤ := highs w - (lows w : ℤ)

@[simp] theorem height_append (u v : Word) : height (u ++ v) = height u + height v := by
  simp only [height, highs_append, lows_append, Nat.cast_add]
  omega

/-- The path never goes below zero and ends at height k. -/
inductive Walk : Word → ℕ → Prop
  | nil : Walk [] 0
  | rise {w : Word} {k : ℕ} (h : Walk w k) (j : ℕ) : Walk (w ++ [high j]) (k+1)
  | fall {w : Word} {k : ℕ} (h : Walk w (k+1)) (i : ℕ) : Walk (w ++ [low i]) k

abbrev Dyck (w : Word) : Prop := Walk w 0

/-- A string of balanced excursions, each followed by one record low. -/
inductive Record : Word → ℕ → ℕ → Prop
  | nil : Record [] 0 0
  | next {u v : Word} {k l : ℕ} (p : Record u k l) (q : Dyck v) (i : ℕ) :
    Record (u ++ v ++ [low i]) (k + highs v) (l+1)

private theorem proper_cut {u v w : Word} {e : Letter}
    (he : w ++ [e] = u ++ v) (hv : v ≠ []) : ∃ z, w = u ++ z := by
  rcases List.append_eq_append_iff.mp he with ⟨z, hu, hz⟩ | ⟨z, hw, _⟩
  · have hl := congrArg List.length hz
    have hp := List.length_pos_iff.mpr hv
    simp only [List.length_cons, List.length_nil, List.length_append] at hl
    have hz0 : z = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[], by simp [hu, hz0]⟩
  · exact ⟨z, hw⟩

namespace Walk
variable {w : Word} {k : ℕ}

theorem counts (p : Walk w k) : highs w = lows w + k := by
  induction p with
  | nil => rfl
  | rise _ _ ih => simp [ih, Nat.add_assoc]
  | fall _ _ ih =>
    simp only [highs_append, lows_append, highs, lows]
    omega

theorem endpoint (p : Walk w k) : height w = k := by
  unfold height
  have := p.counts
  omega

theorem nonnegative (p : Walk w k) {u v : Word} (he : w = u ++ v) :
    0 ≤ height u := by
  induction p generalizing u v with
  | nil =>
    simp only [eq_comm (a := ([] : Word)), List.append_eq_nil_iff] at he
    simp [he.1, height]
  | rise h j ih =>
    by_cases hv : v = []
    · simp only [hv, List.append_nil] at he
      rw [← he, (h.rise j).endpoint]
      positivity
    obtain ⟨z, hz⟩ := proper_cut he hv
    exact ih hz
  | fall h i ih =>
    by_cases hv : v = []
    · simp only [hv, List.append_nil] at he
      rw [← he, (h.fall i).endpoint]
      positivity
    obtain ⟨z, hz⟩ := proper_cut he hv
    exact ih hz

end Walk

namespace Record
variable {w : Word} {k l : ℕ}

theorem counts (p : Record w k l) : highs w = k ∧ lows w = k + l := by
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | next _ q _ ih =>
    have := q.counts
    simp only [highs_append, lows_append, highs, lows]
    omega

theorem endpoint (p : Record w k l) : height w = -(l : ℤ) := by
  unfold height
  have := p.counts
  omega

theorem first (p : Record w k l) {u v : Word} (he : w = u ++ v) (hv : v ≠ []) :
    height w < height u := by
  induction p generalizing u v with
  | nil =>
    have hx := List.append_eq_nil_iff.mp he.symm
    exact (hv hx.2).elim
  | @next a b k l p q i ih =>
    obtain ⟨z, hz⟩ := proper_cut he hv
    have ha := p.endpoint
    rw [(p.next q i).endpoint]
    rcases List.append_eq_append_iff.mp hz with ⟨y, hu, hy⟩ | ⟨y, hy, _⟩
    · have := q.nonnegative hy
      rw [hu, height_append]
      omega
    · by_cases hy0 : y = []
      · simp only [hy0, List.append_nil] at hy
        rw [← hy, ha]
        omega
      have := ih hy hy0
      omega

end Record

theorem split (w : Word) :
    ∃ u v : Word, ∃ k l j : ℕ, w = u ++ v ∧ Record u k l ∧ Walk v j := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[], [], 0, 0, 0, rfl, .nil, .nil⟩
  | append_singleton w e ih =>
    obtain ⟨u, v, k, l, j, rfl, hp, hv⟩ := ih
    cases e with
    | high t => exact ⟨_, _, _, _, _, List.append_assoc _ _ _, hp, hv.rise t⟩
    | low i =>
      cases j with
      | zero => exact ⟨_, [], _, _, 0, (List.append_nil _).symm, hp.next hv i, .nil⟩
      | succ j => exact ⟨_, _, _, _, _, List.append_assoc _ _ _, hp, hv.fall i⟩

/-- The displayed split is the first global minimum, including the
possibility of the empty prefix and the empty suffix. -/
theorem first_minimum (w : Word) :
    ∃ u v : Word, ∃ k l j : ℕ, w = u ++ v ∧ Record u k l ∧ Walk v j ∧
      (∀ x y, u = x ++ y → y ≠ [] → height u < height x) ∧
      (∀ x y, v = x ++ y → height u ≤ height (u ++ x)) := by
  obtain ⟨u, v, k, l, j, h, hp, hv⟩ := split w
  refine ⟨u, v, k, l, j, h, hp, hv, fun _ _ hx hy => hp.first hx hy, ?_⟩
  intro x y hx
  rw [height_append]
  exact le_add_of_nonneg_right (hv.nonnegative hx)

end WeightedSpectrum.Affine
