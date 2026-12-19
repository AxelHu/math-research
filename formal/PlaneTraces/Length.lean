import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

open Finset

/-!
# The length of the plane-curve square algebra

The arithmetic part of preprint #178, Sections 1 and 5. A regular layer is
the binomial expansion of the coefficient of z^q in
(1+2z)^g (1+z)^(b-g-q). We handle the exponent -1 separately. The
geometric identification with a transverse Hilbert function is an input.
-/

set_option autoImplicit false

namespace PlaneTraces

/-- Extend Fibonacci one step to the left while keeping a natural index.
The values at 0, 1, 2 are 1, 0, 1. -/
def shiftedFib : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.fib n

@[simp] lemma shiftedFib_succ (n : ℕ) : shiftedFib (n + 1) = Nat.fib n := rfl

lemma shiftedFib_add_two (n : ℕ) :
    shiftedFib (n + 2) = shiftedFib n + shiftedFib (n + 1) := by
  cases n with
  | zero => rfl
  | succ n => exact Nat.fib_add_two

/-- The Lucas sequence in a form that includes its index zero. -/
def lucas (n : ℕ) : ℕ := Nat.fib n + 2 * shiftedFib n

@[simp] theorem lucas_zero : lucas 0 = 2 := rfl

@[simp] theorem lucas_one : lucas 1 = 1 := rfl

theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas n + lucas (n + 1) := by
  unfold lucas
  rw [Nat.fib_add_two, shiftedFib_add_two]
  ring

/-- The binomial transform with t = b + 2 - 2g.
At the bicanonical boundary t = 0 the last term is 2^g. -/
def transform (g t : ℕ) : ℕ :=
  ∑ i ∈ range (g + 1), g.choose i * 2 ^ i * shiftedFib (t + g - i)

@[simp] lemma transform_zero (t : ℕ) : transform 0 t = shiftedFib t := by
  simp [transform]

lemma transform_succ (g t : ℕ) :
    transform (g + 1) t = transform g (t + 1) + 2 * transform g t := by
  let f (i : ℕ) := g.choose i * 2 ^ i * shiftedFib (t + 1 + g - i)
  let h (i : ℕ) := g.choose i * 2 ^ i * shiftedFib (t + g - i)
  have endZero : f (g + 1) = 0 := by
    unfold f
    rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _), zero_mul, zero_mul]
  have shift :
      (∑ i ∈ range (g + 1), f (i + 1)) + shiftedFib (t + (g + 1)) =
        transform g (t + 1) := by
    have hsum := sum_range_succ' f (g + 1)
    rw [sum_range_succ f (g + 1), endZero, add_zero] at hsum
    have hzero : f 0 = shiftedFib (t + (g + 1)) := by
      simp [f, Nat.add_comm 1 g, Nat.add_assoc]
    rw [hzero] at hsum
    exact hsum.symm
  have expand (i : ℕ) :
      (g + 1).choose (i + 1) * 2 ^ (i + 1) * shiftedFib (t + (g + 1) - (i + 1)) =
        f (i + 1) + 2 * h i := by
    unfold f h
    rw [Nat.choose_succ_succ, pow_succ,
      show t + (g + 1) - (i + 1) = t + g - i by omega,
      show t + 1 + g - (i + 1) = t + g - i by omega]
    ring
  unfold transform at *
  rw [sum_range_succ']
  simp only [expand, sum_add_distrib, ← mul_sum, Nat.choose_zero_right, pow_zero, mul_one, one_mul, Nat.sub_zero]
  rw [add_right_comm, shift]

theorem transform_even (k t : ℕ) :
    transform (2 * k) t = 5 ^ k * shiftedFib (t + 2 * k) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      transform_succ, transform_succ, transform_succ, ih, ih, ih]
    rw [show t + 1 + 1 + 2 * k = t + 2 * k + 2 by omega,
      show t + 1 + 2 * k = t + 2 * k + 1 by omega,
      show t + (2 * k + 1 + 1) = t + 2 * k + 2 by omega,
      shiftedFib_add_two, pow_succ]
    ring

theorem transform_odd (k t : ℕ) :
    transform (2 * k + 1) t = 5 ^ k * lucas (t + 2 * k) := by
  rw [transform_succ, transform_even, transform_even,
    show t + 1 + 2 * k = t + 2 * k + 1 by omega, shiftedFib_succ]
  unfold lucas
  ring

/-- Generic length in the notation of Theorem 1, with the index r explicit. -/
def closedLength (g r : ℕ) : ℕ :=
  5 ^ (g / 2) * if g % 2 = 0 then Nat.fib r else lucas r

theorem transform_eq_closed (g t : ℕ) (hp : 0 < t + g) :
    transform g t = closedLength g (t + g - 1) := by
  unfold closedLength
  split
  next he =>
    have eq : transform g t = transform (2 * (g / 2)) t := by
      congr 1
      omega
    rw [eq, transform_even,
      show t + 2 * (g / 2) = (t + g - 1) + 1 by omega, shiftedFib_succ]
  next ho =>
    have eq : transform g t = transform (2 * (g / 2) + 1) t := by
      congr 1
      omega
    rw [eq, transform_odd, show t + 2 * (g / 2) = t + g - 1 by omega]

/-- The contribution of the i-th monomial of (1 + 2z)^g to degree q,
before multiplying by its coefficient. Here n = b - g. -/
def diagonal (n i q : ℕ) : ℕ :=
  if i ≤ q then (n - q).choose (q - i) else 0

/-- The shifted Pascal diagonal includes no terms when i > n. -/
theorem sum_diagonal (n i : ℕ) :
    (∑ q ∈ range (n + 1), diagonal n i q) = Nat.fib (n + 1 - i) := by
  by_cases hi : i ≤ n
  · have hzero : (∑ q ∈ range i, diagonal n i q) = 0 := by
      refine sum_eq_zero fun q hq => ?_
      exact if_neg (not_le_of_gt (mem_range.mp hq))
    calc
      (∑ q ∈ range (n + 1), diagonal n i q) =
          ∑ q ∈ range (i + (n - i + 1)), diagonal n i q := by
            rw [show i + (n - i + 1) = n + 1 by omega]
      _ = ∑ u ∈ range (n - i + 1), diagonal n i (i + u) := by
            rw [sum_range_add, hzero, zero_add]
      _ = ∑ u ∈ range (n - i + 1), (n - i - u).choose u := by
            apply sum_congr rfl
            intro u _
            unfold diagonal
            rw [if_pos (by omega : i ≤ i + u), Nat.add_sub_cancel_left, Nat.sub_add_eq]
      _ = ∑ p ∈ antidiagonal (n - i), p.2.choose p.1 :=
            (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun a b => b.choose a) (n - i)).symm
      _ = ∑ p ∈ antidiagonal (n - i), p.1.choose p.2 :=
            Finset.Nat.sum_antidiagonal_swap (f := fun p => p.1.choose p.2)
      _ = Nat.fib (n + 1 - i) := by
            rw [show n + 1 - i = n - i + 1 by omega, Nat.fib_succ_eq_sum_choose]
  · rw [show n + 1 - i = 0 by omega, Nat.fib_zero]
    refine sum_eq_zero fun q hq => ?_
    have := mem_range.mp hq
    exact if_neg (by omega : ¬ i ≤ q)

/-- [z^q] (1+2z)^g (1+z)^(n-q) in the regular range q ≤ n. -/
def layer (g n q : ℕ) : ℕ :=
  ∑ i ∈ range (g + 1), g.choose i * 2 ^ i * diagonal n i q

theorem sum_layer (g n : ℕ) :
    (∑ q ∈ range (n + 1), layer g n q) =
      ∑ i ∈ range (g + 1), g.choose i * 2 ^ i * Nat.fib (n + 1 - i) := by
  unfold layer
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum, sum_diagonal]

theorem layer_vanishes (g n q : ℕ) (hqn : q ≤ n) (hq : g + n < 2 * q) : layer g n q = 0 := by
  unfold layer
  refine sum_eq_zero fun i hi => ?_
  have := mem_range.mp hi
  unfold diagonal
  split
  next h =>
    rw [Nat.choose_eq_zero_of_lt (by omega : n - q < q - i), mul_zero]
  next => exact mul_zero _

/-- The regular range b ≥ 2g is parametrized by n = b - g ≥ g. -/
theorem regular_length (g n : ℕ) (hg : g ≤ n) :
    (∑ q ∈ range ((g + n) / 2 + 1), layer g n q) = closedLength g (n + 1) := by
  let stop := (g + n) / 2 + 1
  have bound : stop ≤ n + 1 := by unfold stop; omega
  have zeroTail : (∑ i ∈ range (n + 1 - stop), layer g n (stop + i)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    apply layer_vanishes <;> unfold stop at * <;> omega
  have extend : (∑ q ∈ range stop, layer g n q) =
      ∑ q ∈ range (n + 1), layer g n q := by
    calc
      _ = ∑ q ∈ range (stop + (n + 1 - stop)), layer g n q := by
          rw [sum_range_add (layer g n) stop (n + 1 - stop), zeroTail, add_zero]
      _ = _ := by rw [Nat.add_sub_of_le bound]
  rw [extend, sum_layer]
  calc
    _ = transform g (n + 2 - g) := by
      unfold transform
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show n + 2 - g + g - i = n + 1 - i + 1 by omega, shiftedFib_succ]
    _ = _ := by
      rw [transform_eq_closed _ _ (by omega : 0 < n + 2 - g + g),
        show n + 2 - g + g - 1 = n + 1 by omega]

/-- At b = 2g - 2 the initial regular layers have q ≤ g - 2.
The next two dimensions are 2^g - 1 and 1. -/
theorem boundary_length (g : ℕ) (hg : 2 ≤ g) :
    (∑ q ∈ range (g - 2 + 1), layer g (g - 2) q) + (2 ^ g - 1) + 1 =
      closedLength g (g - 1) := by
  have hp : 1 ≤ (2 : ℕ) ^ g := Nat.one_le_pow _ _ (by decide)
  rw [add_assoc, Nat.sub_add_cancel hp, sum_layer, sum_range_succ]
  have last : g.choose g * 2 ^ g * Nat.fib (g - 2 + 1 - g) = 0 := by
    rw [show g - 2 + 1 - g = 0 by omega, Nat.fib_zero, mul_zero]
  rw [last, add_zero]
  calc
    _ = transform g 0 := by
      unfold transform
      rw [sum_range_succ]
      have finalTerm : g.choose g * 2 ^ g * shiftedFib (0 + g - g) = 2 ^ g := by
        simp [shiftedFib]
      rw [finalTerm]
      congr 1
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show 0 + g - i = (g - 2 + 1 - i) + 1 by omega, shiftedFib_succ]
    _ = _ := by rw [transform_eq_closed _ _ (by omega : 0 < 0 + g), zero_add]

/-- The alternating expansion of [z^(g-1)] (1+2z)^g / (1+z). -/
theorem penultimate_coefficient (g : ℕ) :
    (∑ i ∈ range g, (2 : ℤ) ^ i * (-1 : ℤ) ^ (g - 1 - i) * g.choose i) =
      2 ^ g - 1 := by
  have h := add_pow (2 : ℤ) (-1) g
  rw [sum_range_succ, show (2 : ℤ) + (-1) = 1 by decide,
    one_pow, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one] at h
  have negation :
      (∑ i ∈ range g, (2 : ℤ) ^ i * (-1 : ℤ) ^ (g - i) * g.choose i) =
        -(∑ i ∈ range g, (2 : ℤ) ^ i * (-1 : ℤ) ^ (g - 1 - i) * g.choose i) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show g - i = g - 1 - i + 1 by omega, pow_succ]
    ring
  rw [negation] at h
  omega

/-- Plane genus, also giving zero on a line and on a conic. -/
def genus (e : ℕ) : ℕ := (e - 1) * (e - 2) / 2

lemma regular_range (d e : ℕ) (he : e ≤ 2 * d + 5) :
    2 * genus e ≤ e * (2 * d + 3) := by
  unfold genus
  calc
    _ ≤ (e - 1) * (e - 2) := by omega
    _ ≤ _ := Nat.mul_le_mul (Nat.sub_le e 1) (by omega)

lemma boundary_range (d : ℕ) :
    (2 * d + 6) * (2 * d + 3) = 2 * genus (2 * d + 6) - 2 ∧
      2 ≤ genus (2 * d + 6) := by
  have hg : genus (2 * d + 6) = (2 * d + 5) * (d + 2) := by
    unfold genus
    rw [show 2 * d + 6 - 1 = 2 * d + 5 by omega,
      show 2 * d + 6 - 2 = 2 * d + 4 by omega,
      show (2 * d + 5) * (2 * d + 4) = 2 * ((2 * d + 5) * (d + 2)) by ring]
    omega
  have identity : (2 * d + 6) * (2 * d + 3) + 2 = 2 * genus (2 * d + 6) := by
    rw [hg]
    ring
  have large : 18 ≤ (2 * d + 6) * (2 * d + 3) :=
    Nat.mul_le_mul (by omega : 6 ≤ 2 * d + 6) (by omega : 3 ≤ 2 * d + 3)
  omega

/-- Sum of the dimensions specified in the plane-curve theorem.
The endpoint uses the two exceptional layers explicitly. -/
def layerTotal (d e : ℕ) : ℕ :=
  let g := genus e
  let b := e * (2 * d + 3)
  if e = 2 * d + 6 then
    (∑ q ∈ range (g - 2 + 1), layer g (g - 2) q) + (2 ^ g - 1) + 1
  else
    ∑ q ∈ range (b / 2 + 1), layer g (b - g) q

theorem plane_length (d e : ℕ) (he : e ≤ 2 * d + 6) :
    layerTotal d e = closedLength (genus e) (e * (2 * d + 3) - genus e + 1) := by
  unfold layerTotal
  dsimp only
  split
  next hb =>
    subst e
    obtain ⟨h, hg⟩ := boundary_range d
    rw [boundary_length _ hg]
    have idx : (2 * d + 6) * (2 * d + 3) - genus (2 * d + 6) + 1 =
        genus (2 * d + 6) - 1 := by omega
    rw [idx]
  next hb =>
    have h := regular_range d e (by omega)
    have hsum := regular_length (genus e) (e * (2 * d + 3) - genus e) (by omega)
    rw [Nat.add_sub_of_le (by omega : genus e ≤ e * (2 * d + 3))] at hsum
    exact hsum

end PlaneTraces
