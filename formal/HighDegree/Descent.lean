import HighDegree.FourValues
import Mathlib.Algebra.CharP.Basic

/-!
# Algebra in the completely split fiber criterion

In affine coordinates the three Hessian entries generate the unit ideal,
and at least one has degree N - 2.  Permute that entry into the first
position.  Two linear relations cannot be independent once N ≥ 5.

The differential calculations use cleared coefficients, with a dot and
two dots represented by the suffixes 1 and 2.
-/

namespace HighDegree.Descent

open Polynomial

theorem proportional {K : Type*} [Field K]
    {x y z u v w a b c : K[X]}
    (primitive : ∃ l m n : K[X], l*x + m*y + n*z = 1)
    (hx : 3 ≤ x.natDegree)
    (h₁ : u*x + v*y + w*z = 0) (h₂ : a*x + b*y + c*z = 0)
    (hv : v.natDegree ≤ 1) (hw : w.natDegree ≤ 1)
    (hb : b.natDegree ≤ 1) (hc : c.natDegree ≤ 1) :
    v*c - w*b = 0 ∧ w*a - u*c = 0 ∧ u*b - v*a = 0 := by
  obtain ⟨d, H, H', H''⟩ :=
    FourValues.constant_cross primitive (by omega : 2 ≤ x.natDegree) h₁ h₂ hv hw hb hc
  have hzero : C d = (0 : K[X]) := by
    by_contra hd
    have dx : x ≠ 0 := by
      intro h
      simp [h] at hx
    have dl : (v*c - w*b).natDegree ≤ 2 := by
      apply (natDegree_sub_le _ _).trans
      exact max_le ((natDegree_mul_le).trans (Nat.add_le_add hv hc))
        ((natDegree_mul_le).trans (Nat.add_le_add hw hb))
    rw [H, natDegree_mul hd dx] at dl
    omega
  simp [H,H',H'',hzero]

/-- Comparing the residues of the descended expression recovers indices
strictly between zero and the characteristic. -/
theorem same_index {K : Type*} [Field K] {p r s : ℕ} [CharP K p]
    (hr : 0 < r) (hrp : r < p) (hs : 0 < s) (hsp : s < p)
    (h : ((r : K)-1) / (r : K) = ((s : K)-1) / (s : K)) : r = s := by
  have small (n : ℕ) (h₀ : 0 < n) (hp : n < p) : (n : K) ≠ 0 := by
    intro hz
    exact hp.not_ge (Nat.le_of_dvd h₀ ((CharP.cast_eq_zero_iff K p n).mp hz))
  have he := (div_eq_div_iff (small _ hr hrp) (small _ hs hsp)).mp h
  have ec : (r : K) = (s : K) := by linear_combination he
  have aux (x y : ℕ) (hxy : x < y) (hy : y < p) (heq : (x : K) = (y : K)) : False := by
    apply small (y-x) (by omega) (by omega)
    rw [Nat.cast_sub hxy.le,heq,sub_self]
  exact le_antisymm (le_of_not_gt (fun hlt => aux s r hlt hrp ec.symm))
    (le_of_not_gt (fun hlt => aux r s hlt hsp ec))

section

variable {K : Type*} [CommRing K]

/-- Euler identities convert the second derivative into a Hessian relation. -/
theorem hessian (N A B A1 B1 A2 B2 U V UU UV VV : K)
    (left : (N - 1)*U = A*UU + B*UV)
    (right : (N - 1)*V = A*UV + B*VV)
    (chain : A1^2*UU + 2*A1*B1*UV + B1^2*VV + A2*U + B2*V = 0) :
    ((N - 1)*A1^2 + A2*A)*UU + (2*(N - 1)*A1*B1 + A2*B + B2*A)*UV +
    ((N - 1)*B1^2 + B2*B)*VV = 0 := by
  linear_combination (N - 1)*chain - A2*left - B2*right

/-- Denominator and numerator for the descended function in the paper. -/
theorem gamma (N f f1 f2 B B1 B2 : K) :
    let A := f*B
    let A1 := f1*B + f*B1
    let A2 := f2*B + 2*f1*B1 + f*B2
    let M0 := (N - 1)*A1^2 + A2*A
    let M1 := 2*(N - 1)*A1*B1 + A2*B + B2*A
    let M2 := (N - 1)*B1^2 + B2*B
    M0 - f*M1 + f^2*M2 = (N - 1)*(B*f1)^2 ∧
    M1 - 2*f*M2 = f2*B^2 + 2*N*B*B1*f1 := by
  dsimp
  constructor <;> ring

end

end HighDegree.Descent
