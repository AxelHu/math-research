import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Mathlib.RingTheory.Coprime.Lemmas

/-!
The polynomial step of the resonance-class lemma. A single operator with
disjoint class spectra suffices. No diagonalizability, choice of basis or
multiplicity bound is assumed; coprime annihilating polynomials are enough.
-/

open Polynomial Module

namespace ResonantClocks

variable {R E ι : Type*} [Field R] [AddCommGroup E] [Module R E]

theorem stable_polynomial (T : End R E) (V : Submodule R E)
    (hV : ∀ x ∈ V, T x ∈ V) (p : R[X]) {x : E} (hx : x ∈ V) :
    (aeval T p) x ∈ V := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, LinearMap.add_apply]
      exact V.add_mem hp hq
  | monomial n a =>
      rw [aeval_monomial, Module.End.mul_apply]
      have hpow : (T ^ n) x ∈ V := by
        induction n with
        | zero => simpa using hx
        | succ n ih =>
          rw [pow_succ', Module.End.mul_apply]
          exact hV _ ih
      exact V.smul_mem a hpow

theorem annihilated_multiple {T : End R E} {p q : R[X]} {x : E}
    (hp : (aeval T p) x = 0) (hd : p ∣ q) : (aeval T q) x = 0 := by
  obtain ⟨s,rfl⟩ := hd
  rw [mul_comm, map_mul, Module.End.mul_apply, hp, map_zero]

variable [Fintype ι]

/-- Uniform block projector with a single polynomial, independent of the vector. -/
theorem class_projector (p : ι → R[X]) (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (i : ι) :
    ∃ q : R[X], ∀ (T : End R E) (x : ι → E),
    (∀ j, (aeval T (p j)) (x j) = 0) →
    (aeval T q) (∑ j, x j) = x i := by
  classical
  let J := Finset.univ.erase i
  have hc : IsCoprime (p i) (∏ j ∈ J, p j) :=
    IsCoprime.prod_right fun j hj => hp (Finset.mem_erase.mp hj).1.symm
  obtain ⟨a,b,hab⟩ := hc
  refine ⟨b * ∏ j ∈ J, p j, fun T x hx => ?_⟩
  rw [map_sum, Finset.sum_eq_single i]
  · have hid := congrArg (fun q => (aeval T q) (x i)) hab
    simp only [map_add, map_mul, LinearMap.add_apply, Module.End.mul_apply, hx, map_zero,
      zero_add, map_one, Module.End.one_apply] at hid
    rw [map_mul, Module.End.mul_apply]
    exact hid
  · intro j _ hji
    exact annihilated_multiple (hx j) (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem p (show j ∈ J from Finset.mem_erase.mpr
        ⟨hji,Finset.mem_univ j⟩)) _)
  · simp

/-- Membership in an invariant subspace is classwise. -/
theorem split_classes (T : End R E) (V : Submodule R E)
    (hV : ∀ x ∈ V, T x ∈ V) (p : ι → R[X])
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j))) (x : ι → E)
    (hx : ∀ j, (aeval T (p j)) (x j) = 0) :
    (∑ j, x j) ∈ V ↔ ∀ j, x j ∈ V := by
  constructor
  · intro h i
    obtain ⟨q,hq⟩ := class_projector (E := E) p hp i
    rw [← hq T x hx]
    exact stable_polynomial T V hV q h
  · intro h
    exact V.sum_mem fun i _ => h i

end ResonantClocks
