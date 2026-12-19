import EllipticTraces

/-! Independent statements of the formal part of the elliptic calculations.
The geometric identification of the leading ideal and the transverse slice
is proved in the paper. -/
open EllipticTraces Finset

example (m q : ℕ) (hm : 2 ≤ m) :
    0 < (standard m q).card ↔ 2*q ≤ m := by
  rw [standard_count m hm, cycle_support hm]

example (m q : ℕ) (hq : 0 < q) (h : 2*q ≤ m) :
    q * (standard m q).card = m * (m-q-1).choose (q-1) := by
  rw [standard_count m (by omega)]
  exact quotient hq h

example (q : ℕ) (hq : 0 < q) : (standard (2*q) q).card = 2 := by
  rw [standard_count _ (by omega), boundary hq]

example (d : ℕ) :
    ∑ q ∈ range ((6*d+9)/2+1), (standard (6*d+9) q).card =
    Nat.fib (6*d+9+1) + Nat.fib (6*d+9-1) := jacobian_total d

example {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (A B : K) (smooth : 4*A^3+27*B^2 ≠ 0)
    (S : Submodule K V) (x c : V)
    (h₁ : (-12*A) • x + (-18*B) • c ∈ S)
    (h₂ : (-36*B) • x + (8*A^2) • c ∈ S) :
    x ∈ S ∧ c ∈ S := low_orders A B smooth S x c h₁ h₂

section
variable {R : Type*} [CommRing R]

example (I : Ideal R) (a b : R) (n : ℕ)
    (h : ∀ i : ℕ, ∀ x ∈ I^i, a*x ∈ I^(i+1) → x ∈ I^(i+1)) (d : b-a ∈ I) :
    Ideal.span {b} ⊓ I^n = Ideal.span {b} * I^n := strict h d n

example (I : Ideal R) (a b x : R) (n : ℕ) (hx : x ∈ I^n)
    (h : ∀ i : ℕ, ∀ y ∈ I^i, a*y ∈ I^(i+1) → y ∈ I^(i+1)) (d : b-a ∈ I) :
    (∃ y, x-b*y ∈ I^(n+1)) ↔ ∃ y ∈ I^n, x-a*y ∈ I^(n+1) :=
  quotient_layer h d n hx

example (c n u : R) (s : ℕ) (y : ℕ → R) (nilp : n^2 = 0)
    (regular : Function.Injective (c * ·)) (h₀ : y 0 = c) (h₁ : y 1 = c*u+n)
    (cone : ∀ j, j+2 ≤ s → y 0 * y (j+2) = y 1 * y (j+1)) :
    ∀ j, j ≤ s → y j = c*u^j + (j : R)*n*u^(j-1) :=
  forced nilp regular s y h₀ h₁ cone

example (c n u : R) (d : ℕ) (hu : IsUnit u) (root : coordinate c n u (d+2) = 0) :
    -coordinate c n u (d+1) = n*u^d := EllipticTraces.reverse c n u hu d root
end
