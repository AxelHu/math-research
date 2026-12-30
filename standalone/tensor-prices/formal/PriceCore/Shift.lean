module

public import PriceCore.Minimal

/-! Forcing one multiplicative direction while preserving previous equalities. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

variable {T : Type*} [CommMonoid T] {S : Model T}

variable {f : T → ℝ}

/-- Logarithmic price after tensoring with the nth power of a. -/
def shift (f : T → ℝ) (a : T) (n : ℕ) (x : T) : ℝ :=
  f (a ^ n * x) - n * f a

theorem shift_blocks (h : Gauge S f) (hp : Stable f) (a : T) :
    Blocks S (shift f a) where
  norm n := by
    constructor
    · simp [shift, hp a n]
    · intro x y e
      exact sub_le_sub (h.mono (S.step_mul (a ^ n) e)) le_rfl
    · intro r x
      unfold shift
      rw [← S.scale_mul, h.scale]
      ring
    · intro x y z e
      simp only [shift, exp_sub, ← add_div]
      exact div_le_div_of_nonneg_right (h.tri (S.sum_mul (a ^ n) e)) (exp_pos _).le
  pair i j x y := by
    unfold shift
    rw [pow_add, mul_mul_mul_comm, Nat.cast_add]
    linarith [h.sub (a ^ i * x) (a ^ j * y)]
  power i k x := by
    unfold shift
    rw [pow_mul, ← mul_pow, hp, Nat.cast_mul]
    ring

theorem shift_le (h : Gauge S f) (hp : Stable f) (a : T) :
    Blocks.envelope (shift f a) ≤ f := by
  intro x
  simpa [shift] using (shift_blocks h hp a).le x 0

theorem shift_eq_of_full (h : Gauge S f) (hp : Stable f) (a x : T)
    (he : ∀ n : ℕ, f (a ^ n * x) = f (a ^ n) + f x) :
    Blocks.envelope (shift f a) x = f x := by
  apply le_antisymm (shift_le h hp a x)
  apply le_ciInf
  intro n
  unfold shift
  rw [he, hp]
  linarith

theorem mul_of_shift_le (h : Gauge S f) (hp : Stable f) {a : T}
    (he : f ≤ Blocks.envelope (shift f a)) (x : T) :
    f (a * x) = f a + f x := by
  have hi := (he x).trans ((shift_blocks h hp a).le x 1)
  simp only [shift, pow_one, Nat.cast_one, one_mul] at hi
  linarith [h.sub a x]

end PhasePrices
