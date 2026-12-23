import CutOverlaps.HistoryPosteriorPure
import CutOverlaps.HistoryPosteriorTemplate

/-! For identical targets the entropy is charged per position. A
level at which nothing splits has exactly zero additive error. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}

variable [Fintype C] [Fintype V] [Nonempty V] {L M a : ℝ} {n k : ℕ}

variable (hp : ∀ x, 0 < p x) (hq : ∀ g, 0 ≤ q g)
    (one : ∑ x, p x = 1) (unit : ∑ g, q g = 1)

include hp hq one unit

theorem row_plain (c : X → C) (v : X → V) (z : G → Row X k → Z)
    (bound : ∀ x y, (∀ i, c (y i) = c (x i)) →
      collision q z x y ≤ tolerance (L*hamming (fun i => v (x i)) (fun i => v (y i))))
    (hk : 0 < k) (pos : 0 < L) (wide : 1 ≤ M)
    (card : (Fintype.card V:ℝ) ≤ M^n) (nn : 0 ≤ a) :
    conditional p c v ≤ factor M n a L *
      (reported (wordLaw p k) q (fun r i => c (r i)) z / k) + slack a n := by
  have main := short (wordLaw_pos hp k) hq (wordLaw_total one k) unit
    (c := fun r i => c (r i)) (z := z) (v := fun r i => v (r i)) (univ : Finset (Fin k))
    (fun _ _ _ i bad => (bad (mem_univ i)).elim)
    (fun x y h => bound x y (congrFun h)) pos wide card nn
  rw [conditional_row hp one,card_univ,Fintype.card_fin] at main
  have positive : 0 < (k:ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ positive).mp
  rw [mul_add,mul_left_comm (k:ℝ),mul_div_cancel₀ _ positive.ne']
  exact main

theorem row (c : X → C) (v : X → V) (z : G → Row X k → Z)
    (bound : ∀ x y, (∀ i, c (y i) = c (x i)) →
      collision q z x y ≤ tolerance (L*hamming (fun i => v (x i)) (fun i => v (y i))))
    (hk : 0 < k) (pos : 0 < L) (wide : 1 ≤ M)
    (card : (Fintype.card V:ℝ) ≤ M^n) (nn : 0 ≤ a) :
    conditional p c v ≤ factor M n a L *
      (reported (wordLaw p k) q (fun r i => c (r i)) z / k) +
      if 0 < conditional p c v then slack a n else 0 := by
  split
  · exact row_plain hp hq one unit c v z bound hk pos wide card nn
  · have h := reported_nonneg (fun x => wordLaw_pos hp k x) hq (fun r i => c (r i)) z
    rw [add_zero]
    exact le_trans (le_of_not_gt ‹_›) (mul_nonneg (factor_positive wide nn pos n).le
      (div_nonneg h (Nat.cast_nonneg _)))

end CutOverlaps.History.Posterior
