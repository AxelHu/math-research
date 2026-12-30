module

public import PhaseRigidity.Network
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Finite certificates of consistency

If all closed walks of length strictly less than twice the vertex count
have trivial gain, so do all closed walks. The argument uses a shortest
walk to each vertex from the chosen root of its own component.
-/

namespace PhaseRigidity.Network

open Finset
open scoped Classical

variable {V A : Type*} [CommGroup A] [Fintype V] (G : Network V A)

noncomputable def ball (x : V) (n : ℕ) : Finset V :=
  univ.filter (fun y => ∃ l ≤ n, ∃ a, G.Walk x y l a)

variable {G} {x y : V} {n m : ℕ}

theorem mem_ball : y ∈ G.ball x n ↔ ∃ l ≤ n, ∃ a, G.Walk x y l a := by simp [ball]

theorem self_mem_ball (G : Network V A) (x : V) (n : ℕ) : x ∈ G.ball x n :=
  mem_ball.mpr ⟨0,Nat.zero_le _,1,Walk.nil x⟩

theorem ball_mono (G : Network V A) (x : V) (h : m ≤ n) : G.ball x m ⊆ G.ball x n := by
  intro y hy
  obtain ⟨l,hl,a,he⟩ := mem_ball.mp hy
  exact mem_ball.mpr ⟨l,hl.trans h,a,he⟩

theorem Reach.closed_ball (h : G.Reach x y) (he : G.ball x (n+1) ⊆ G.ball x n) :
    y ∈ G.ball x n := by
  obtain ⟨_,_,hw⟩ := h
  induction hw with
  | nil => exact G.self_mem_ball _ _
  | snoc _ edge ih =>
    obtain ⟨l,hl,a,h⟩ := mem_ball.mp ih
    exact he (mem_ball.mpr ⟨_, Nat.succ_le_succ hl,_,h.snoc edge⟩)

theorem Reach.ball_growth (h : G.Reach x y) (hy : y ∉ G.ball x n) :
    n + 1 ≤ (G.ball x n).card := by
  induction n with
  | zero => exact card_pos.mpr ⟨x, G.self_mem_ball _ _⟩
  | succ n ih =>
    have sub := G.ball_mono x (Nat.le_succ n)
    have hn : y ∉ G.ball x n := fun h => hy (sub h)
    have lt := card_lt_card (show G.ball x n ⊂ G.ball x (n+1) from
      ⟨sub,fun he => hn (h.closed_ball he)⟩)
    exact (ih hn).trans_lt lt

theorem Reach.short (h : G.Reach x y) :
    ∃ n < Fintype.card V, ∃ a, G.Walk x y n a := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have hy : y ∈ G.ball x (Fintype.card V - 1) := by
    by_contra hn
    have hlt := card_lt_card (show G.ball x (Fintype.card V - 1) ⊂ univ from
      ⟨subset_univ _,fun he => hn (he (mem_univ _))⟩)
    rw [card_univ] at hlt
    have := h.ball_growth hn
    omega
  obtain ⟨n,hn,a,hw⟩ := mem_ball.mp hy
  exact ⟨n,by omega,a,hw⟩

/-- A bound on the number of transitions in a failing certificate. -/
theorem consistent_iff_short :
    G.Consistent ↔ ∀ x n a, n < 2 * Fintype.card V → G.Walk x x n a → a = 1 := by
  refine ⟨fun h _ _ _ _ hw => h hw,fun hc => consistent_iff.mpr ?_⟩
  have hs (x : V) : ∃ n b, n < Fintype.card V ∧ G.Walk (G.root x) x n b := by
    obtain ⟨n,hn,b,h⟩ := (G.reach_root x).short
    exact ⟨n,b,hn,h⟩
  choose n b hn h using hs
  refine ⟨b,fun x y a he => ?_⟩
  have hy := h y
  rw [← (step he).reach.root_eq] at hy
  have hw := ((h x).snoc he).trans hy.reverse
  have hlen : n x + 1 + n y < 2 * Fintype.card V := by
    have := hn x
    have := hn y
    omega
  exact (mul_inv_eq_one.mp (hc _ _ _ hlen hw)).symm

theorem exists_obstruction (h : ¬ G.Consistent) :
    ∃ x n a, n < 2 * Fintype.card V ∧ G.Walk x x n a ∧ a ≠ 1 := by
  rw [consistent_iff_short] at h
  push Not at h
  exact h

end PhaseRigidity.Network
