module
public import CommutingLifts.ModularDefectExchange

/-!
# The coefficient of a square times singleton factors, for every partition
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv Cumulants Cumulants.Alternant

namespace Tableau

variable {n m : ℕ} {lam : Fin m → ℕ}
    {w u : Fin n → Fin m} {σ : Perm (Fin m)}
    {c : Fin n} {a b : Fin m} {S : Finset (Fin n × Fin n)}


variable (H : 4 ≤ n)

theorem row_difference (h : Ballot lam w) :
    pairs H w - three H w =
      (if begins H w 0 1 then 1 else 0) +
      (if begins H w 0 2 then 1 else 0) -
      (if begins H w 2 0 then 1 else 0) := by
  unfold pairs three begins
  by_cases e : w (x₀ H) < w (x₁ H)
  · have := first_row H h
    have := second_row H h e
    rcases third_row H h e with k|k
    · have := fourth_low H h e k
      split_ifs <;> omega
    · have := fourth_high H h e k
      split_ifs <;> omega
  · split_ifs <;> omega

theorem initial_count (lam : Fin m → ℕ) (a b : ℕ) :
    (∑ w : Fin n → Fin m with Ballot lam w, if begins H w a b then (1 : ℤ) else 0) =
      (initialWords H lam a b).card := by
  rw [← sum_filter,filter_filter,initialWords,sum_const,nsmul_eq_mul,mul_one]

theorem square_count (lam : Fin m → ℕ) :
    (∑ w : Fin n → Fin m with Ballot lam w, pairs H w) -
      (∑ w : Fin n → Fin m with Ballot lam w, three H w) =
      ((initialWords H lam 0 1).card : ℤ) := by
  rw [← sum_sub_distrib]
  trans ∑ w : Fin n → Fin m with Ballot lam w, ((if begins H w 0 1 then (1 : ℤ) else 0) +
      (if begins H w 0 2 then 1 else 0) - (if begins H w 2 0 then 1 else 0))
  · exact sum_congr rfl fun _ hw => row_difference H (mem_filter.mp hw).2
  rw [sum_sub_distrib,sum_add_distrib,initial_count,initial_count,initial_count,
    exchange_count,add_sub_cancel_right]

/-- The ballot prefix 0101 is a fixed standard square, followed by arbitrary
single-cell steps. Its count is f^{lam/(2,2)} when the size agrees. -/
def square (n : ℕ) (lam : Fin m → ℕ) : ℕ :=
  if h : 4 ≤ n then (initialWords h lam 0 1).card else 0

theorem square_test (ha : Antitone lam) {p q r s : Fin n} (hp : p < q) (hq : q < r) (hr : r < s) :
    Board.readScore n lam (Board.witness q r s p) = (square n lam : ℤ) := by
  have g : 4 ≤ n := by omega
  have h₃ : (x₃ g).rev < (x₂ g).rev := by simp [x₃,x₂]
  have h₂ : (x₂ g).rev < (x₁ g).rev := by simp [x₂,x₁]
  have h₁ : (x₁ g).rev < (x₀ g).rev := by simp [x₁,x₀]
  rw [Board.same_square lam hp hq hr h₃ h₂ h₁,Board.square_difference lam h₃ h₂ h₁,
    pairs_formula g ha,three_formula g ha,square_count,square,dite_eq_left g]

theorem local_mass (ha : Antitone lam) {a b j : Fin n} {W : ModularDefect.Board (Fin n)}
    {U : Finset (Fin n)} (h : W.Twins a b j U) :
    quadratic (W.defect lam a b j) = (U.card : ℤ) * square n lam := by
  rw [Board.twins_eval lam h]
  trans ∑ _x ∈ U, (square n lam : ℤ)
  · exact sum_congr rfl fun x hx => square_test ha (h.before x hx) h.left h.right
  rw [sum_const,nsmul_eq_mul]

end Tableau

end ModularDefect

end
end CommutingLifts
