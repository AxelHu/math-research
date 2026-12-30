module

public import PriceLine.Code

/-!
# The exact traffic at each cut

A cut k separates the first k sites from all remaining sites. Every
digit to the right crosses towards the left endpoint. In the reversed
description the corresponding tail goes towards the right endpoint.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

open Finset Real

variable {C : Type*} [Group C] {n : ℕ} {A : Fin n → Type*} [∀ i, Group (A i)]
variable (l : ∀ i, C →* A i)

def width (i : Fin n) : ℝ := log (Nat.card (letters l i))

def tailWidth (k : ℕ) : ℝ := ∑ i : Fin n, if k ≤ i.val then width l i else 0

/-- The unphased cut-rank ratio, with the division in the reals. -/
def cutSize (k : ℕ) : ℝ :=
  (Nat.card (front l k).range : ℝ) * Nat.card (front (backward l) (n-k)).range / Nat.card C

def traffic (k : ℕ) : ℝ := tailWidth l k + tailWidth (backward l) (n-k)

theorem width_nonneg (i : Fin n) : 0 ≤ width l i := log_natCast_nonneg _

/-- The product of the tail digit dimensions is the number of
completions of every feasible prefix. -/
theorem completion_card {l : ∀ i, C →* A i} (h : Separates l) {k : ℕ} (hk : k ≤ n) :
    Nat.card (front l k).range *
      (∏ i : Fin n, if k ≤ i.val then Nat.card (letters l i) else 1) = Nat.card C := by
  rw [front_card_prod l hk,← h.full_card,front_card_prod l le_rfl,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rcases lt_or_ge i.val k with hi | hi
  · simp [hi,hi.not_ge]
  simp [hi,hi.not_gt]

variable [∀ i, Finite (A i)]

theorem tail_price {l : ∀ i, C →* A i} (h : Separates l) {k : ℕ} (hk : k ≤ n) :
    log (Nat.card (front l k).range) + tailWidth l k = log (Nat.card C) := by
  let p (i : Fin n) := if k ≤ i.val then Nat.card (letters l i) else 1
  have hn (i) : (p i : ℝ) ≠ 0 := by
    unfold p
    split
    · exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    simp
  have he : (Nat.card (front l k).range : ℝ) * (∏ i, (p i : ℝ)) = Nat.card C := by
    rw [← Nat.cast_prod,← Nat.cast_mul,completion_card h hk]
  rw [← he,log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (prod_ne_zero_iff.mpr fun i _ => hn i),
    log_prod (fun i _ => hn i)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : k ≤ i.val <;> simp [p,width,hi]

variable [Finite C] {l}

theorem Separates.traffic_eq (h : Separates l) {k : ℕ} (hk : k ≤ n) :
    traffic l k = log (Nat.card C) - log (cutSize l k) := by
  have hp := tail_price h hk
  have hs := tail_price h.backward (Nat.sub_le n k)
  have h₁ : (Nat.card (front l k).range : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h₂ : (Nat.card (front (Line.backward l) (n-k)).range : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [traffic,cutSize,log_div (mul_ne_zero h₁ h₂) (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    log_mul h₁ h₂]
  linarith

end PhasePrices.Line
