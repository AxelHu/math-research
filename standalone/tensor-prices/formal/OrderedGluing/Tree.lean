module

public import OrderedGluing.Move

@[expose] public section

/-!
# Existence of a common tree

The tree records the deleted players and the transported word at
each step. Its challenge sets are nested fiber products. No measure
or complex number occurs in this construction.
-/

namespace OrderedPhases.Power

open Link Stack

/-- A complete gluing schedule. At each internal node every surviving
player is replaced by two children, one on each projection. -/
inductive Tree {D : Type} : {J X : Type} → (J → X → D) → Word X → ℕ → Prop
  | stop {J X : Type} (L : J → X → D) (w : Word X) (h : IsEmpty J) :
      Tree L w 0
  | glue {J X : Type} {L : J → X → D} {w : Word X} (S : J → Prop)
      {t : Word (Link (bundle L S))} {n : ℕ}
      (active : ∃ j, S j) (lift : Transport (bundle L S) w t)
      (next : Tree (questions L S) t n) : Tree L w (n+1)

variable {D : Type}

private theorem tree_aux [DecidableEq D] (n : ℕ) :
    ∀ {J X : Type} [Fintype J] (L : J → X → D) (w : Word X), Cancels L w →
      ∀ a : Finset ℕ, a.card ≤ n →
        (∀ j k, k ∈ paths 0 (2*w.length) → k ≤ score (L j) w → k ∈ a) →
        ∃ m ≤ n, Tree L w m := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro J X _ L w hc a ha hidden
    cases isEmpty_or_nonempty J with
    | inl h => exact ⟨0, Nat.zero_le _, .stop L w h⟩
    | inr h =>
      obtain ⟨j, S, t, hj, ht, hn, hscore⟩ := move L w hc
      have hj' := hidden j _ (score_mem hc j) le_rfl
      let b := a.erase (score (L j) w)
      have hd : b.card < n := (Finset.card_erase_lt_of_mem hj').trans_le ha
      have hb : ∀ r k, k ∈ paths 0 (2*t.length) → k ≤ score (questions L S r) t → k ∈ b := by
        intro r k hk hle
        rw [ht.size] at hk
        have hl := hle.trans_lt (hscore r)
        exact Finset.mem_erase.mpr ⟨hl.ne, hidden j k hk hl.le⟩
      obtain ⟨m, hm, htree⟩ := ih _ hd (questions L S) t hn b le_rfl hb
      exact ⟨m+1, Nat.succ_le_of_lt (hm.trans_lt hd), .glue S ⟨j, hj⟩ ht htree⟩

/-- Ballot path bound, also valid for an empty player set or an empty
word. A nonempty player set and the empty word require one gluing. -/
theorem tree {J X : Type} [Fintype J] (L : J → X → D) (w : Word X) (h : Cancels L w) :
    ∃ m ≤ ballot 0 (2*w.length), Tree L w m := by
  classical
  exact tree_aux _ L w h (paths 0 (2*w.length)) (paths_card_le _ _) (fun _ _ hk _ => hk)

end OrderedPhases.Power
