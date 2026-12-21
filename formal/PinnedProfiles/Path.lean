import PinnedProfiles.Light
import PinnedProfiles.Price

/-! Deterministic scheduling losses, one global event, heavy children and reliability. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


variable {Ω : Type*}

theorem count_nonneg (J : ℕ) (f : ℕ → Prop) : 0 ≤ count (range J) f :=
  sum_nonneg (fun _ _ => mark_nonneg _)

theorem triple_count (J : ℕ) (mid lightStep ok : ℕ → Prop) :
    count (range J) (fun i => ¬(mid i ∧ ¬lightStep i ∧ ok i)) ≤
    count (range J) (fun i => ¬mid i) + count (range J) lightStep +
    count (range J) (fun i => ¬ok i) := by
  unfold count
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h : mid i <;> by_cases e : lightStep i <;> by_cases t : ok i <;>
    norm_num [mark,h,e,t]

variable {I Γ H K : Type*} [Fintype Ω] [Fintype I] [Fintype H]
  {J b : ℕ} (T : Tilt Ω I J) (R : Γ → ReverseTree Ω H K J b) (hd : 0 < T.delta)

def eligible (mid : ℕ → Ω → Prop) (p ε a u : ℝ) (i : ℕ) (x : Ω) : Prop :=
  mid i x ∧ ¬light T.μ T.cell p i x ∧ reliable T R hd ε a u i x

def kept (admissible : Ω → Prop) (mid : ℕ → Ω → Prop) (p ε a u η : ℝ) : Ω → Prop :=
  few (fun x => T.E x ∧ admissible x) (eligible T R hd mid p ε a u) J (η * J)

def discarded (E admissible : Ω → Prop) := fun x => E x ∧ ¬admissible x

/-- At a tilted path off the global error, the light tail and the compressed
set, at least ηJ/3 tests of stability or reverse information must fail. -/
theorem path_alternative {ε a u p η : ℝ} {admissible : Ω → Prop}
    {mid : ℕ → Ω → Prop} (hη : η ≤ 1)
    (hm : ∀ x, T.E x → admissible x →
      count (range J) (fun i => ¬mid i x) ≤ η/3 * J)
    {x} (hx : 0 < (T.law hd).w x) :
    η/3 * J ≤ (J:ℝ) * (mark (discarded T.E admissible x) +
      mark (manyLight T.μ T.cell J p (η/3*J) x) + mark (kept T R hd admissible mid p ε a u η x)) +
      count (range J) (fun i => ¬reliable T R hd ε a u i x) := by
  have he := T.supported hd hx
  let A := discarded T.E admissible x
  let B := manyLight T.μ T.cell J p (η/3*J) x
  let C := kept T R hd admissible mid p ε a u η x
  let z := count (range J) (fun i => ¬reliable T R hd ε a u i x)
  have hn : 0 ≤ z := count_nonneg J _
  change η/3 * J ≤ (J:ℝ) * (mark A + mark B + mark C) + z
  by_cases hs : A ∨ B ∨ C
  · have hk : 1 ≤ mark A + mark B + mark C := by
      rcases hs with h | h | h
      · rw [show mark A = 1 by simp [mark,h]]
        linarith [mark_nonneg B,mark_nonneg C]
      · rw [show mark B = 1 by simp [mark,h]]
        linarith [mark_nonneg A,mark_nonneg C]
      · rw [show mark C = 1 by simp [mark,h]]
        linarith [mark_nonneg A,mark_nonneg B]
    have hj := Nat.cast_nonneg (α:=ℝ) J
    linarith [mul_le_mul_of_nonneg_left hk hj,mul_le_mul_of_nonneg_right hη hj]
  have ha : admissible x := by_contra fun hh => hs (.inl ⟨he,hh⟩)
  have hb : count (range J) (fun i => light T.μ T.cell p i x) < η/3 * J :=
    lt_of_not_ge fun h => hs (.inr (.inl h))
  have hc : η * J < count (range J) (fun i => ¬eligible T R hd mid p ε a u i x) :=
    lt_of_not_ge fun h => hs (.inr (.inr ⟨⟨he,ha⟩,h⟩))
  apply le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (add_nonneg (mark_nonneg A) (mark_nonneg B)) (mark_nonneg C)))
  have ht : count (range J) (fun i => ¬eligible T R hd mid p ε a u i x) ≤
      count (range J) (fun i => ¬mid i x) +
      count (range J) (fun i => light T.μ T.cell p i x) + z :=
    triple_count J (fun i => mid i x) (fun i => light T.μ T.cell p i x)
      (fun i => reliable T R hd ε a u i x)
  linarith [hm x he ha]

end PinnedProfiles
