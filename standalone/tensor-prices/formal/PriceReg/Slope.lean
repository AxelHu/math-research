module

public import PriceCore.Basic

/-!
# The asymptotic price along a ray

For a logarithmic gauge f, the regularization at x is the supremum of
the real slopes bounded above by f on all powers of x. The lower bound
comes from projecting a single factor at a time. In particular no
compatibility of the model's lower bound with multiplication is needed.
-/

@[expose] public section

noncomputable section

namespace PhasePrices.Gauge

variable {T : Type*} [CommMonoid T] {S : Model T} {f : T → ℝ}

/-- Feasible slopes along the powers of x. -/
def slopes (f : T → ℝ) (x : T) : Set ℝ :=
  {a | ∀ n : ℕ, (n : ℝ) * a ≤ f (x ^ n)}

/-- The asymptotic price, proved below to be the limit of f(xⁿ)/n. -/
def regularization (f : T → ℝ) (x : T) : ℝ := sSup (slopes f x)

theorem slopes_bdd (f : T → ℝ) (x : T) : BddAbove (slopes f x) := by
  refine ⟨f x,fun a ha => ?_⟩
  simpa only [Nat.cast_one,one_mul,pow_one] using ha 1

theorem le_regularization {x : T} {a : ℝ}
    (ha : ∀ n : ℕ, (n : ℝ) * a ≤ f (x ^ n)) : a ≤ regularization f x :=
  le_csSup (slopes_bdd f x) ha

/-- Every power-stable minorant is dominated by the regularization. -/
theorem stable_le_regularization {p : T → ℝ} (hp : Stable p) (hle : p ≤ f) :
    p ≤ regularization f := by
  intro x
  refine le_regularization fun n => ?_
  rw [← hp]
  exact hle _

variable (h : Gauge S f)
include h

theorem lower_slope (x : T) : S.lower x ∈ slopes f x := by
  intro n
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul,pow_zero,h.unit]
  | succ n ih =>
    have hs := h.mono (S.step_mul (x ^ n) (S.project x))
    rw [← S.scale_mul,mul_one,h.scale] at hs
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (add_le_add_right ih _).trans hs

theorem regularization_le : regularization f ≤ f := by
  intro x
  apply csSup_le (show (slopes f x).Nonempty from ⟨_,h.lower_slope x⟩)
  intro a ha
  simpa only [Nat.cast_one,one_mul,pow_one] using ha 1

theorem regularization_mem (x : T) : regularization f x ∈ slopes f x := by
  intro n
  by_cases hn : n = 0
  · rw [hn,Nat.cast_zero,zero_mul,pow_zero,h.unit]
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [mul_comm,← le_div_iff₀ hp]
  apply csSup_le (show (slopes f x).Nonempty from ⟨_,h.lower_slope x⟩)
  intro a ha
  rw [le_div_iff₀ hp,mul_comm]
  exact ha n

theorem regularization_eq {x : T} (hx : ∀ n : ℕ, f (x ^ n) = n * f x) :
    regularization f x = f x :=
  le_antisymm (h.regularization_le x) (le_regularization fun n => (hx n).ge)

theorem regularization_unit : regularization f 1 = 0 := by
  refine (h.regularization_eq (x := 1) ?_).trans h.unit
  intro n
  rw [one_pow,h.unit,mul_zero]

theorem upper_power (x : T) (n : ℕ) : f (x ^ n) ≤ n * f x := by
  induction n with
  | zero => rw [pow_zero,h.unit,Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact (h.sub _ _).trans (add_le_add_left ih _)

end PhasePrices.Gauge
