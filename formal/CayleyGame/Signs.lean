import CayleyGame.Pairs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! # Sorting pairwise commuting or anticommuting involutions -/

namespace CayleyGame

variable {X M : Type*}

section Expansion

variable [Fintype X] [DecidableEq X]

lemma expand_left (f g : X → ℤ) (w : List X) :
    mixed f g w = ∑ x, f x * mixed (delta x) g w := by
  induction w with
  | nil => simp [mixed]
  | cons y w ih =>
    simp only [mixed, ih, mul_sub, Finset.sum_sub_distrib]
    simp [delta, ite_mul]

lemma expand_right (f g : X → ℤ) (w : List X) :
    mixed f g w = ∑ x, g x * mixed f (delta x) w := by
  have h (w : List X) : alternating g w = ∑ x, g x * alternating (delta x) w := by
    induction w with
    | nil => simp [alternating]
    | cons y w ih =>
      simp only [alternating, ih, mul_sub, Finset.sum_sub_distrib]
      simp [delta]
  induction w with
  | nil => simp [mixed]
  | cons y w ih =>
    simp only [mixed, ih, h, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by ring)

end Expansion

namespace Signs

variable [Ring M]

def sign (k : ℤ) (z : M) : M := if Even k then z else -z

lemma sign_sub (k m : ℤ) (z : M) : sign (k-m) z = sign k (sign m z) := by
  by_cases h : Even k <;> by_cases e : Even m <;> simp [sign, Int.even_sub, h, e]

lemma left (k : ℤ) (x y : M) : x * sign k y = sign k (x*y) := by
  unfold sign
  split <;> simp

lemma right (k : ℤ) (x y : M) : sign k x * y = sign k (x*y) := by
  unfold sign
  split <;> simp

def bit (x : M) (k : ℤ) : M := if Even k then 1 else x

lemma bit_sub {x : M} (hx : x*x = 1) (k m : ℤ) :
    bit x (k-m) = bit x k * bit x m := by
  by_cases h : Even k <;> by_cases e : Even m <;> simp [bit, Int.even_sub, h, e, hx]

lemma commute_bit {x y : M} (k m : ℤ) (h : x*y = sign k (y*x)) :
    sign (k*m) (bit y m * x) = x * bit y m := by
  by_cases hm : Even m
  · simp [sign, bit, hm]
  · simpa [bit, sign, Int.even_mul, hm] using h.symm

variable [DecidableEq X]

def dropAt (A : X → M) (p x : X) : M := if x = p then 1 else A x

/-- Move all copies of one observable to the left. The exponent
of the sign is a mixed coefficient against its commutation signs. -/
lemma extract (A : X → M) (p : X) (hp : A p * A p = 1) (g : X → ℤ)
    (hc : ∀ x, dropAt A p x * A p = sign (g x) (A p * dropAt A p x)) (w : List X) :
    (w.map A).prod = sign (mixed g (delta p) w)
      (bit (A p) (alternating (delta p) w) * (w.map (dropAt A p)).prod) := by
  induction w with
  | nil => simp [mixed, alternating, sign, bit]
  | cons x w ih =>
    have hx : A x = bit (A p) (delta p x) * dropAt A p x := by
      by_cases e : x = p <;> simp [dropAt, bit, delta, e]
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, ih, left,
      mixed, alternating, bit_sub hp, sign_sub, mul_assoc, ← mul_assoc (bit _ (alternating _ w)),
      ← left (g x * _), ← right (g x * _), commute_bit _ _ (hc x)]
    rw [hx]
    simp only [mul_assoc]

variable [Fintype X]

lemma remove_one (A : X → M) (p : X) (hp : A p * A p = 1)
    (hc : ∀ x, A x * A p = A p * A x ∨ A x * A p = -(A p * A x)) (w : List X)
    (h0 : alternating (delta p) w = 0)
    (h2 : ∀ x, x ≠ p → Even (mixed (delta x) (delta p) w)) :
    (w.map A).prod = (w.map (dropAt A p)).prod := by
  classical
  let g := fun x => if A x * A p = A p * A x then (0 : ℤ) else 1
  have h (x : X) : dropAt A p x * A p = sign (g x) (A p * dropAt A p x) := by
    by_cases he : x = p
    · simp [he, dropAt, sign, g]
    by_cases ha : A x * A p = A p * A x
    · simp [dropAt, he, g, ha, sign]
    · simpa [dropAt, he, g, ha, sign] using (hc x).resolve_left ha
  have hg : Even (mixed g (delta p) w) := by
    rw [expand_left, even_iff_two_dvd]
    refine Finset.dvd_sum (fun x _ => even_iff_two_dvd.mp ?_)
    by_cases he : x = p
    · simp [he, g]
    · exact (h2 x he).mul_left _
  rw [extract A p hp g h, h0]
  simp [sign, bit, hg]

/-- Any family of local reflections with Pauli commutation signs
has trivial product along a balanced list passing modulo two. -/
theorem sort (A : X → M) (hi : ∀ x, A x * A x = 1)
    (hc : ∀ x y, A x * A y = A y * A x ∨ A x * A y = -(A y * A x))
    (w : List X) (h0 : ∀ x, alternating (delta x) w = 0)
    (h2 : ∀ x y, x ≠ y → Even (mixed (delta x) (delta y) w)) :
    (w.map A).prod = 1 := by
  suffices aux : ∀ s : Finset X, (∀ x ∉ s, A x = 1) → (w.map A).prod = 1 from
    aux Finset.univ (by simp)
  intro s
  induction s using Finset.induction_on generalizing A with
  | empty =>
    intro h
    refine List.prod_eq_one (fun x hx => ?_)
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact h _ (by simp)
  | @insert p s _ ih =>
    intro h
    rw [remove_one A p (hi p) (fun x => hc x p) w (h0 p) (fun x => h2 x p)]
    apply ih
    · intro x
      by_cases he : x = p <;> simp [dropAt, he, hi]
    · intro x y
      by_cases hx : x = p <;> by_cases hy : y = p <;>
        simp [dropAt, hx, hy, hc x y]
    · intro x hx
      by_cases he : x = p
      · simp [dropAt, he]
      · simp [dropAt, he, h x (by simp [he, hx])]

end Signs

end CayleyGame
