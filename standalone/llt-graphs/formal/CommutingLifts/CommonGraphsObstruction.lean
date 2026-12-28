module
public import CommutingLifts.CommonGraphsParity
public import CommutingLifts.CommonGraphsCondition

/-!
# The obstruction for two equal rows, including positive real weights
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Six

private def permute (v : Fin 6 → Fin 6) (h : ∀ i j, v i = v j → i = j) :
    Relabelling :=
  Equiv.ofBijective v (Finite.injective_iff_bijective.mp (fun {i j} => h i j))

/-- A factorization of K₆ into five perfect matchings. -/
theorem obstruction (G : Multi 6) (hf : Fits (profile (complete 6) 3) G)
    (h : G.score (one 6) = 6) : False := by
  let w := edgeValue G.edge
  have ht : size w = 6 := moved_size hf h (Equiv.refl _)
  have h₁ : w 0 1 + w 2 3 + w 4 5 ≤ 1 :=
    at_most_one hf h (Equiv.refl _)
  have h₂ : w 0 2 + w 1 4 + w 3 5 ≤ 1 :=
    at_most_one hf h (permute ![0,2,1,4,3,5] (by decide))
  have h₃ : w 0 3 + w 1 5 + w 2 4 ≤ 1 :=
    at_most_one hf h (permute ![0,3,1,5,2,4] (by decide))
  have h₄ : w 0 4 + w 1 3 + w 2 5 ≤ 1 :=
    at_most_one hf h (permute ![0,4,1,3,2,5] (by decide))
  have h₅ : w 0 5 + w 1 2 + w 3 4 ≤ 1 :=
    at_most_one hf h (permute ![0,5,1,2,3,4] (by decide))
  unfold size at ht
  omega

variable (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem impossible : ¬Expansion R (profile (complete 6) 3) := by
  intro h
  obtain ⟨G,hf,hG⟩ := h.hit (one 6) 6 (by rw [six_edges]; decide)
  exact obstruction G hf hG

end Six

variable (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Removing a matching outside six pairwise attacking vertices.
The edges between different parts are arbitrary. -/
inductive Extends : {n : ℕ} → Attacks n → ℕ → Prop
  | seed {A : Attacks 6} (ha : ∀ i j, i < j → A i j = true) : Extends A 3
  | pair {n k : ℕ} {A : Attacks (n+2)} {σ : Perm (Fin (n+2))}
      (hs : Extract σ) (ha : A (σ 0) (σ 1) = true)
      (next : Extends (rest A σ) k) : Extends A (k+1)

theorem Extends.large {n k : ℕ} {A : Attacks n} (h : Extends A k) :
    3 ≤ k ∧ n = 2*k := by
  induction h <;> omega

theorem upper {n k : ℕ} {A : Attacks n} (ha : ∀ i j, i < j → A i j = true) :
    profile A k = profile (complete n) k := by
  have hi (c : Labels n) (w : Binary n) : inv A c w = inv (complete n) c w := by
    unfold inv internal
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i < j ∧ c i = c j
    · simp [ha i j h.1,complete]
    simp only [ite_eq_right h]
  funext c
  simp only [profile,slice,hi]

theorem Extends.impossible {n k : ℕ} {A : Attacks n} (h : Extends A k) :
    ¬Expansion R (profile A k) := by
  induction h with
  | seed ha => rw [upper ha]; exact Six.impossible R
  | pair hs ha step ih =>
    have ht := step.large
    exact fun h => ih (h.at_pair hs ha (by omega))

theorem complete_impossible (k : ℕ) (hk : 3 ≤ k) :
    ¬Expansion R (profile (complete (2*k)) k) := by
  revert hk
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro h
    by_cases he : k = 2
    · subst k
      exact Six.impossible R
    rw [Nat.mul_succ]
    intro hp
    have hq := hp.condition (by rfl) (by omega)
    exact ih (by omega) hq

end CommonGraphs

end
end CommutingLifts
