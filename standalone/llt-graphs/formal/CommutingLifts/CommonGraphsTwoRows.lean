module
public import CommutingLifts.CommonGraphsSeparation
public import CommutingLifts.CommonGraphsNegative
public import CommutingLifts.CommonGraphsThreshold

/-!
# Two-row classification for coincident boxes and universal two-row existence
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

variable {n k : ℕ} (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

theorem no_third (hn : 6 ≤ n) : ¬Expansion R (profile (complete n) 3) := by
  rcases eq_or_lt_of_le hn with rfl|h
  · exact Six.impossible R
  intro e
  obtain ⟨P,hP⟩ := e.full
  exact hP.impossible h

/-- A set of pairwise attacking positions with at least six members,
together with a perfect matching on the other positions. The size of
the second row is three plus the number of matched pairs. -/
inductive Barrier : {n : ℕ} → Attacks n → ℕ → Prop
  | core {n : ℕ} {A : Attacks n} (hn : 6 ≤ n)
      (ha : ∀ i j, i < j → A i j = true) : Barrier A 3
  | pair {n k : ℕ} {A : Attacks (n+2)} {σ : Perm (Fin (n+2))}
      (hs : Extract σ) (ha : A (σ 0) (σ 1) = true)
      (next : Barrier (rest A σ) k) : Barrier A (k+1)

theorem Barrier.sizes {A : Attacks n} (h : Barrier A k) : 3 ≤ k ∧ 2*k ≤ n := by
  induction h <;> omega

theorem Barrier.blocks {A : Attacks n} (h : Barrier A k) : ¬Expansion R (profile A k) := by
  induction h with
  | core hn ha => rw [upper ha];exact no_third R hn
  | pair hs ha step ih =>
    have := step.sizes
    exact fun e => ih (e.at_pair hs ha (by omega))

theorem barrier_all (hk : 3 ≤ k) (hn : 2*k ≤ n) : Barrier (complete n) k := by
  induction k generalizing n with
  | zero => omega
  | succ j ih =>
    by_cases e : j = 2
    · subst j
      exact Barrier.core hn (fun _ _ _ => rfl)
    obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
    obtain ⟨σ,hσ,_,_⟩ := extraction (show (0 : Fin (m+2)) < 1 by exact Fin.zero_lt_one)
    exact Barrier.pair hσ rfl (ih (by omega) (by omega : 2*j ≤ m))

theorem Cells.barrier (D : Cells (n+1)) (h : Barrier D.attacks k) :
    ¬Expansion R (D.observed k) := by
  have := h.sizes
  rw [D.observed_eq _ (by omega)]
  exact h.blocks R

/-- The threshold is the same for positive weights in any linearly
ordered commutative ring as for a family counted with repetitions. -/
theorem two_row_weights (hn : 2*k ≤ n+1) :
    Expansion R ((coincident (n+1)).observed k) ↔ k ≤ 2 := by
  constructor
  · intro e
    by_contra! hk
    rw [full_profile k (by omega)] at e
    exact (barrier_all hk hn).blocks R e
  exact fun hk => ((coincident (n+1)).small k hk hn).expand R

theorem two_row_counting (hn : 2*k ≤ n+1) :
    Counting ((coincident (n+1)).observed k) ↔ k ≤ 2 :=
  ⟨fun e => (two_row_weights ℤ hn).mp (e.expand ℤ),
   fun hk => (coincident (n+1)).small k hk hn⟩

theorem all_singletons (hn : 2*k ≤ n+1) :
    (∀ D : Cells (n+1), Counting (D.observed k)) ↔ k ≤ 2 :=
  ⟨fun e => (two_row_counting hn).mp (e _),fun hk D => D.small k hk hn⟩

end CommonGraphs

end
end CommutingLifts
