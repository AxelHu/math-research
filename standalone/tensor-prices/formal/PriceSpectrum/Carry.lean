module

public import PriceSpectrum.Rotations

/-! Undoing a carry affects just one cyclic value. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Spectrum

open Finset
open scoped Fin.NatCast

variable {a p d s : ℕ} [NeZero a]

theorem power_pos (hp : 1 < p) (a : ℕ) [NeZero a] : 1 < p^a :=
  one_lt_pow₀ hp (NeZero.ne _)

theorem value_succ (hp : 1 < p) (M : Fin a → ℕ) (i : Fin a) :
    p * value p M (i+1) = value p M i + (p^a-1) * M i := by
  have h := value_next (p:=p) M i
  have hu : p^a * M i ≥ 1 * M i := Nat.mul_le_mul_right _ (power_pos hp a).le
  rw [Nat.sub_mul]
  omega

theorem value_ge (hp : 1 ≤ p) (M : Fin a → ℕ) (i : Fin a) :
    size M ≤ value p M i := by
  rw [size,value_eq]
  exact sum_le_sum fun j _ => Nat.le_mul_of_pos_left _ (pow_pos hp _)

theorem split_mark (hp : 1 < p) (i j : Fin a) :
    value p (mark (i-1) p) j = value p (mark i 1) j + mark i (p^a-1) j := by
  rw [← show (p^a-1)*mark i 1 j = mark i (p^a-1) j by simp [mark],
      ← value_succ hp,value_mark,value_mark,show i-1-j=i-(j+1) by rw [← sub_add_eq_sub_sub,add_comm]]
  ring

omit [NeZero a] in
theorem peel {M : Fin a → ℕ} {i : Fin a} {k : ℕ} (h : k ≤ M i) :
    ∃ N, M = N + mark i k := by
  refine ⟨M - mark i k, ?_⟩
  funext j
  symm
  apply Nat.sub_add_cancel
  by_cases hj : j = i <;> simp [mark,hj,h]

theorem digit_limit (p : ℕ) {M : Fin a → ℕ} (hm : ∀ i, M i < p)
    (i : Fin a) : value p M i ≤ p^a-1 := by
  suffices h : ∀ n, weighed p (rotate M i) n + 1 ≤ p^n by
    unfold value
    have := h a
    omega
  intro n
  induction n with
  | zero => simp [weighed]
  | succ n ih =>
    have h := Nat.mul_le_mul_left (p^n) (show rotate M i (↑n) + 1 ≤ p from hm _)
    rw [mul_add, mul_one] at h
    rw [weighed,sum_range_succ, ← weighed,pow_succ]
    omega

theorem minimum_occupied (hp : 1 < p) {M : Fin a → ℕ} (hs : 0 < size M)
    {i : Fin a} (h : ∀ j, value p M i ≤ value p M j) : 0 < M i := by
  by_contra! hc
  have e := value_succ hp M i
  rw [Nat.eq_zero_of_le_zero hc, mul_zero,add_zero] at e
  have hl := lt_of_lt_of_le hs (value_ge hp.le M (i+1))
  have hl' := Nat.mul_lt_mul_of_pos_right hp hl
  have := h (i+1)
  omega

end PhasePrices.Spectrum
