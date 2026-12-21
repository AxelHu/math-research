import CayleyGame.Odd
import CayleyGame.Pairs
import Mathlib.Tactic.LinearCombination

/-! # From word constraints to the four-term integer system -/

namespace CayleyGame

open Row

variable {H : Type*} [Group H] [DecidableEq H]

def FirstOrder (w : List (Row H)) : Prop :=
  ∀ a t, alternating (delta t) (w.map (question a)) = 0

def SecondOrder (w : List (Row H)) : Prop :=
  ∀ a t u, t ≠ u → mixed (delta t) (delta u) (w.map (question a)) = 0

/-- The signed multiplicity is exactly k times the incidence relation. -/
def Counts (w : List (Row H)) (k : ℤ) : Prop :=
  (∀ i, alternating (delta (E i)) w = k) ∧
  (∀ i, alternating (delta (O i)) w = -k)

lemma first_of_cancel {w : List (Row H)} (h : Cancels question w) : FirstOrder w :=
  fun a _ => (h a).signed_zero _

lemma second_of_cancel {w : List (Row H)} (h : Cancels question w) : SecondOrder w :=
  fun a _ _ htu => (h a).mixed_zero _ _ (delta_disjoint htu)

/-- The two rows giving a question at the specified player. -/
lemma split_question {a i u : H} (ha : u * a = i) :
    (fun x => delta i (question a x)) =
    (fun x => delta (E i) x + delta (O u) x) := by
  subst i
  funext x
  cases x <;> simp [question, delta]

lemma FirstOrder.counts {w : List (Row H)} (h : FirstOrder w) :
    Counts w (-alternating (delta (O 1)) w) := by
  have he (i u : H) : alternating (delta (E i)) w + alternating (delta (O u)) w = 0 := by
    have hz := h (u⁻¹ * i) i
    rwa [alternating_map, split_question (mul_inv_cancel_left u i), alternating_add] at hz
  constructor
  · intro i
    exact eq_neg_of_add_eq_zero_left (he i 1)
  · intro i
    rw [neg_neg]
    exact add_left_cancel ((he 1 i).trans (he 1 1).symm)

lemma Refutation.odd_counts {w : List (Row H)} (h : Refutation w) :
    ∃ k : ℤ, Odd k ∧ Counts w k := by
  refine ⟨_, ?_, (first_of_cancel h.1).counts⟩
  have hp : Even ((w.count (O 1) : ℤ) - alternating (delta (O 1)) w) := parity _ _
  obtain ⟨n, hn⟩ := hp
  have ho := Nat.odd_iff.mp h.2
  rw [Int.odd_iff]
  omega

/-- Pair counts of E-E, O-O, and E-O respectively. -/
structure PairSystem (H : Type*) [Group H] (k : ℤ) where
  A : H → H → ℤ
  D : H → H → ℤ
  B : H → H → ℤ
  even_swap : ∀ i j, i ≠ j → A i j + A j i = k ^ 2
  odd_swap : ∀ i j, i ≠ j → D i j + D j i = k ^ 2
  cross : ∀ i u d, d ≠ 1 →
    A i (d*i) + D u (d*u) + B i (d*u) - B (d*i) u = k ^ 2

def systemOfWord (w : List (Row H)) (k : ℤ) (hc : Counts w k) (h : SecondOrder w) :
    PairSystem H k where
  A i j := mixed (delta (E i)) (delta (E j)) w
  D i j := mixed (delta (O i)) (delta (O j)) w
  B i j := mixed (delta (E i)) (delta (O j)) w
  even_swap i j hij := by
    rw [mixed_swap _ _ (delta_disjoint (by simp [hij])), hc.1, hc.1, pow_two]
  odd_swap i j hij := by
    rw [mixed_swap _ _ (delta_disjoint (by simp [hij])), hc.2, hc.2, pow_two, neg_mul_neg]
  cross i u d hd := by
    have he := h (u⁻¹ * i) i (d*i) (by simpa [eq_comm] using hd)
    have hh : d*u*(u⁻¹*i) = d*i := by rw [mul_assoc, mul_inv_cancel_left]
    rw [mixed_map, split_question (mul_inv_cancel_left u i), split_question hh,
        mixed_add_left, mixed_add_right, mixed_add_right] at he
    have hs := mixed_swap _ _
      (delta_disjoint (show O u ≠ E (d*i) by simp)) w
    rw [hc.2, hc.1] at hs
    linear_combination he - hs

end CayleyGame
