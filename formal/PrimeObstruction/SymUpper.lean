import PrimeObstruction.SymPadding
import CayleyGame.Energy
import Mathlib.Data.Nat.Prime.Factorial

/-!
# The full permutation table admits a lift at a power of (m−1)!

Rows are the two disjoint alphabets. At each player σ the row x
on the left and the row σ x on the right give the same question.
The conclusion is simultaneous for all integral row tests.
-/

noncomputable section
namespace PrimeObstruction.Symmetric

open CayleyGame (Cancels delta alternating alternating_map alternating_add alt_sum alt_mul)
open Sum

variable {X Y : Type*}

section Counts

variable [DecidableEq X] [DecidableEq Y] {w : List (X ⊕ Y)}

lemma matched_counts (e : X ≃ Y) (h : Cancels player w) (x : X) (y : Y) :
    alternating (delta (inl x)) w + alternating (delta (inr y)) w = 0 := by
  let σ := e.trans (Equiv.swap (e x) y)
  have hσ : σ x = y := by simp [σ]
  have hd : (fun z => delta y (player σ z)) =
      fun z => delta (inl x) z + delta (inr y) z := by
    funext z
    cases z with
    | inl i =>
      change delta y (σ i) = _
      simp [delta, ← hσ]
    | inr j => simp [player, delta]
  have he := (h σ).signed_zero (delta y)
  rwa [alternating_map, hd, alternating_add] at he

lemma multiplicity [Fintype X] [Fintype Y] (e : X ≃ Y) (h : Cancels player w)
    {k : ℤ} {x : X} (hx : alternating (delta (inl x)) w = k) (f : X ⊕ Y → ℤ) :
    alternating f w = k * ((∑ i, f (inl i)) - ∑ j, f (inr j)) := by
  have ho (j : Y) : alternating (delta (inr j)) w = -k := by
    rw [← hx]
    exact eq_neg_of_add_eq_zero_right (matched_counts e h x j)
  have he (i : X) : alternating (delta (inl i)) w = k := by
    have hi := matched_counts e h i (e x)
    rw [ho] at hi
    exact eq_of_add_neg_eq_zero hi
  have hf : f = fun z => (∑ i, f (inl i) * delta (inl i) z) +
      (∑ j, f (inr j) * delta (inr j) z) := by
    funext z
    cases z <;> simp [delta]
  conv_lhs => rw [hf]
  rw [alternating_add, alt_sum (fun i z => f (inl i) * delta (inl i) z),
    alt_sum (fun j z => f (inr j) * delta (inr j) z)]
  simp only [alt_mul, he, ho, ← Finset.sum_mul]
  ring

end Counts

theorem factorial_lift (X Y : Type*) [Fintype X] [Fintype Y]
    (hm : 2 ≤ Fintype.card X) (hs : Fintype.card X = Fintype.card Y) :
    ∃ (j : ℕ) (w : List (X ⊕ Y)), Cancels player w ∧ ∀ f : X ⊕ Y → ℤ,
      alternating f w = ((Fintype.card X - 1).factorial : ℤ)^j *
        ((∑ x, f (inl x)) - ∑ y, f (inr y)) := by
  classical
  letI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp hm
  let b := Classical.choice (inferInstance : Nonempty X)
  let e := Fintype.equivOfCardEq hs
  obtain ⟨x, hx⟩ := exists_ne b
  obtain ⟨v, ⟨j, hj⟩, hv⟩ := based_word e b
  obtain ⟨l, hl⟩ : ∃ l, FreeGroup.mk l = v := Quot.exists_rep _
  subst v
  have hc := based_padding hv
  refine ⟨j, CayleyGame.pad (inl b) l, hc, multiplicity e hc (x := x) ?_⟩
  rw [pad_count b x hx, hj _ hx]
  rfl

/-- A single positive multiplier avoids all primes at least m at once. -/
theorem small_prime_support (X Y : Type*) [Fintype X] [Fintype Y]
    (hm : 2 ≤ Fintype.card X) (hs : Fintype.card X = Fintype.card Y) :
    ∃ k : ℕ, 0 < k ∧ (∀ p : ℕ, p.Prime → p ∣ k → p < Fintype.card X) ∧
      ∃ w : List (X ⊕ Y), Cancels player w ∧ ∀ f : X ⊕ Y → ℤ,
        alternating f w = (k : ℤ) * ((∑ x, f (inl x)) - ∑ y, f (inr y)) := by
  obtain ⟨j, w, hw, he⟩ := factorial_lift X Y hm hs
  refine ⟨(Fintype.card X - 1).factorial ^ j, pow_pos (Nat.factorial_pos _) _, ?_,
    w, hw, by simpa only [Nat.cast_pow] using he⟩
  intro p hp hd
  have hl := hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hd)
  omega

end PrimeObstruction.Symmetric
