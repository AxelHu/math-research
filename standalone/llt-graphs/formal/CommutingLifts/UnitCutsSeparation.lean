module
public import CommutingLifts.UnitCutsQuadratic
public import CommutingLifts.UnitCutsPrimes
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Splitting a length detector and testing an arbitrary two-sided matrix relation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace UnitCuts

open Finset
open scoped Classical

namespace Quadratic

section Elimination

variable {S : Type*} [CommRing S]

/-- Substituting g=g'+Qw and subtracting P times the second row
leaves the product of the second generator and one scalar. -/
theorem separate (J D E P Q F g w : S)
    (hp : D = P*J) (hq : E = J*Q) :
    (D*(g+Q*w) - F*w = 0 ∧ J*(g+Q*w)-E*w = 0) ↔
    ((D*Q-F)*w = 0 ∧ J*g = 0) := by
  have e : J*(g+Q*w)-E*w = J*g := by rw [hq]; ring
  have d : D*(g+Q*w)-F*w = P*(J*g)+(D*Q-F)*w := by rw [hp]; ring
  rw [e, d]
  constructor
  · rintro ⟨h,l⟩
    exact ⟨by simpa [l] using h, l⟩
  · rintro ⟨h,l⟩
    exact ⟨by simp [l,h], l⟩

theorem determinant (A B C t J P Q : S) (i m n : ℕ)
    (h : J = A*B+t^m*C) (he : t^n*A = J*Q) (hp : t^i*B = P*J) :
    (P*J*Q-t^(i+n))*J = -(t^(i+m+n)*C) := by
  rw [← hp]
  calc
    _ = t^i*B*(J*Q)-t^(i+n)*J := by ring
    _ = _ := by rw [← he,h,pow_add,pow_add,pow_add]; ring

end Elimination

section Detector
variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
  {X : M → M} {p : M → S} {t : S} {v : M} {l x y : ℕ}

omit [AddCommGroup M] [Module S M] in
lemma intertwine (h : ∀ w, p (X w) = t*p w) (n : ℕ) (w : M) :
    p (X^[n] w) = t^n * p w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', h, ih, pow_succ]
    ring

/-- The witnesses on the right are arbitrary maps vanishing at zero.
They need not preserve the chosen direct summand. -/
theorem detect_leading (X : M → M) (p : M →ₗ[S] S) (v : M)
    (h : ∀ w, p (X w) = t*p w) (hv : p v = 1)
    (hX : X 0 = 0) (drop : X^[l+1] v = 0)
    (lo : t^l ≠ 0) (hi : t^(l+1) = 0) (hx : l < x) (hy : l < y)
    (J K : M → M) (hk : K 0 = 0)
    (s : Finset ℕ) (late : ∀ i ∈ s, l < i) (f : ℕ → S)
    (e : ∀ w, f l • X^[l] w + ∑ i ∈ s, f i • X^[i] w =
      X^[x] (J w) + K (X^[y] w)) : ¬ IsUnit (f l) := by
  have gone (j : ℕ) (hj : l < j) : X^[j] v = 0 := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hj
    rw [hd, Nat.add_comm, Function.iterate_add_apply, drop]
    exact Function.iterate_fixed hX d
  have hs : ∑ i ∈ s, f i • X^[i] v = 0 := by
    apply sum_eq_zero
    intro i mem
    rw [gone i (late i mem), smul_zero]
  specialize e v
  rw [hs, add_zero, gone y hy, hk, add_zero] at e
  have q := congrArg p e
  rw [map_smul, intertwine h, hv, mul_one, intertwine h, nil hi hx, zero_mul,
    smul_eq_mul, mul_comm] at q
  exact fun hu => survive lo hu q

end Detector

end Quadratic

end UnitCuts

end
end CommutingLifts
