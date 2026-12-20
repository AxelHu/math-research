import SharpChain.ProfileRatio

/-! Rank-dependent finite capacities, without conditions outside the interval. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical

theorem value_congr {W W' : ℕ → ℕ} {d : ℕ}
    (h : ∀ j, 1 ≤ j → j < d → W j = W' j) : value W d = value W' d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _|_|_|k
    · rw [value,value]
    · rw [value,value]
    · rw [value,value,h 1 (by omega) (by omega)]
    · change value W (k+3) = value W' (k+3)
      have h1 := ih (k+1) (by omega) (fun j hj h' => h _ hj (by omega))
      have h2 := ih k (by omega) (fun j hj h' => h _ hj (by omega))
      rw [value,h1,h2,h (k+2) (by omega) (by omega)]
      exact (value.eq_4 W' k).symm

universe u
variable {α : Type u} [Lattice α] {r : α → ℕ} {w : α → ℝ}
    {W : ℕ → ℕ} {S : Finset α}

/-- The score bound turned into the ratio inequality, for an interval
starting at rank zero. -/
theorem bound_zero {a b : α} (hr : StrictMono r) (hab : a ≤ b) (ha : r a = 0)
    (hd : 2 ≤ r b) (hs : ∀ x ∈ S, x ∈ Set.Icc a b) (hw : ∀ x, 0 ≤ w x)
    (hW : ∀ i, 1 ≤ i → i < r b → 9600 ≤ W i)
    (hl : ∀ i, 1 ≤ i → i < r b → (positiveLevel S r w i).card ≤ W i) :
    ∃ K ⊆ S, LinearSet K ∧
      (∀ T ⊆ S, LinearSet T → ∑ x ∈ S \ K, w x ≤ ∑ x ∈ S \ T, w x) ∧
      (∑ x ∈ S \ K, w x)^2 ≤ value W (r b) * crossMass S S w := by
  let W' := fun i => max 9600 (W i)
  have hW' (i) : 9600 ≤ W' i := le_max_left _ _
  have he : value W (r b) = value W' (r b) :=
    value_congr (fun i hi hi' => (max_eq_right (hW i hi hi')).symm)
  rw [he]
  apply score_to_distance (value_pos hW' _ hd) hw
  intro t ht
  have hc (i) (hi : r a < i) (hi' : i < r b) :
      (positiveLevel S r (fun x => t*w x) i).card ≤ W' i := by
    rw [scale_positive ht]
    exact (hl _ (by omega) hi').trans (le_max_right _ _)
  have hp := positive_score hr (fun x => mul_nonneg ht.le (hw x))
    hW' hab (by omega) hs hc
  rwa [ha, value_zero, sub_zero] at hp

variable [OrderBot α] [OrderTop α]

/-- The rank profile uses positive masses and is indexed from the
bottom rank. The support need not contain either ambient endpoint. -/
theorem rank_profile (hr : StrictMono r) (hd : 2 ≤ r ⊤ - r ⊥)
    (hw : ∀ x, 0 ≤ w x)
    (hW : ∀ i, 1 ≤ i → i < r ⊤ - r ⊥ → 9600 ≤ W i)
    (hl : ∀ i, 1 ≤ i → i < r ⊤ - r ⊥ →
      (positiveLevel S r w (r ⊥ + i)).card ≤ W i) :
    ∃ K ⊆ S, LinearSet K ∧
      (∀ T ⊆ S, LinearSet T → ∑ x ∈ S \ K, w x ≤ ∑ x ∈ S \ T, w x) ∧
      (∑ x ∈ S \ K, w x)^2 ≤ value W (r ⊤ - r ⊥) * crossMass S S w := by
  let q := fun x => r x - r ⊥
  have hq : StrictMono q := by
    intro x y hxy
    have hx := hr.monotone (bot_le : (⊥ : α) ≤ x)
    have := hr hxy
    unfold q
    omega
  refine bound_zero (a := ⊥) (b := ⊤) hq bot_le (Nat.sub_self _) hd
    (fun _ _ => ⟨bot_le,le_top⟩) hw hW ?_
  intro i hi hi'
  have he : positiveLevel S q w i = positiveLevel S r w (r ⊥ + i) := by
    ext x
    have hx := hr.monotone (bot_le : (⊥ : α) ≤ x)
    have eq : q x = i ↔ r x = r ⊥ + i := by unfold q; omega
    simp only [positiveLevel,Finset.mem_filter,mem_level,eq]
  rw [he]
  exact hl _ hi hi'

end SharpChain.Profile
