module
public import CommutingLifts.ChromaticTailDiagonal
public import Mathlib.RingTheory.Ideal.Cotangent

/-!
# The edge bimodule and the terminal differential module
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticTail

open Finset
open scoped Classical

variable {R : Type*} [CommRing R] {x : R} {m : ℕ}

def edge (x : R) (m : ℕ) : Ideal (Trunc R m) := Ideal.span {difference x m}

lemma edge_mem_iff (hx : x^m = 0) (p : Trunc R m) :
    p ∈ edge x m ↔ fold hx p = 0 := by
  rw [edge, Ideal.mem_span_singleton, fold_zero_iff hx]

def alongEdge (x : R) (m : ℕ) : Trunc R m →ₗ[Trunc R m] edge x m :=
  (LinearMap.mulLeft (Trunc R m) (difference x m)).codRestrict _ fun p =>
    Ideal.mem_span_singleton.mpr (dvd_mul_right _ p)

@[simp] lemma alongEdge_val (p : Trunc R m) :
    (alongEdge x m p).val = difference x m * p := rfl

lemma alongEdge_onto (x : R) (m : ℕ) : Function.Surjective (alongEdge x m) := by
  rintro ⟨p, hp⟩
  obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
  exact ⟨q, rfl⟩

lemma alongEdge_kernel (hx : x^m = 0) :
    (alongEdge x m).ker = Ideal.span {relation x m m} := by
  ext p
  rw [LinearMap.mem_ker, Subtype.ext_iff, alongEdge_val, Ideal.mem_span_singleton]
  exact edge_kernel hx p

/-- The shift by one in the graded statement comes from multiplication by y-x. -/
def bridgeEquiv (hx : x^m = 0) :
    (Trunc R m ⧸ Ideal.span {relation x m m}) ≃ₗ[Trunc R m] edge x m :=
  (Submodule.quotEquivOfEq _ _ (alongEdge_kernel hx).symm).trans
    ((alongEdge x m).quotKerEquivOfSurjective (alongEdge_onto x m))

def tangent (x : R) (m : ℕ) : R →ₗ[R] (edge x m).Cotangent :=
  (((edge x m).toCotangent.comp (alongEdge x m)).restrictScalars R).comp
    (Algebra.linearMap R (Trunc R m))

lemma tangent_apply (s : R) :
    tangent x m s = (edge x m).toCotangent
      (alongEdge x m (algebraMap R _ s)) := rfl

lemma reduce_edge (hx : x^m = 0) (p : Trunc R m) :
    (edge x m).toCotangent (alongEdge x m p) = tangent x m (fold hx p) := by
  rw [tangent_apply, Ideal.toCotangent_eq, alongEdge_val, alongEdge_val,
    ← mul_sub, edge, Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq]
  apply mul_dvd_mul_left
  rw [← fold_zero_iff hx, map_sub, AlgHom.commutes]
  exact sub_self _

lemma tangent_onto (hx : x^m = 0) : Function.Surjective (tangent x m) := by
  intro z
  obtain ⟨w, rfl⟩ := (edge x m).toCotangent_surjective z
  obtain ⟨p, rfl⟩ := alongEdge_onto x m w
  exact ⟨fold hx p, (reduce_edge hx p).symm⟩

lemma tangent_kernel (hx : x^m = 0) :
    (tangent x m).ker = Ideal.span {m * x^(m-1)} := by
  ext s
  rw [LinearMap.mem_ker, Ideal.mem_span_singleton]
  constructor
  · rw [tangent_apply, Ideal.toCotangent_eq_zero, alongEdge_val,
      edge, Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq]
    rintro ⟨p, hp⟩
    have hh : difference x m * (algebraMap R _ s - difference x m * p) = 0 := by
      rw [mul_sub, hp, mul_assoc, sub_self]
    obtain ⟨q, hq⟩ := (edge_kernel hx _).mp hh
    have ht := congrArg (fold hx) hq
    rw [map_sub, AlgHom.commutes, map_mul, difference, fold_mk,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
      zero_mul, sub_zero, map_mul, fold_relation] at ht
    exact ⟨_, ht⟩
  · rintro ⟨q, rfl⟩
    let p := relation x m m * algebraMap R _ q
    have hp : fold hx p = m * x^(m-1) * q := by
      unfold p
      rw [map_mul, fold_relation, AlgHom.commutes]
      rfl
    rw [← hp, ← reduce_edge hx]
    have he : alongEdge x m p = 0 := by
      apply Subtype.ext
      rw [alongEdge_val]
      exact (edge_kernel hx p).mpr (dvd_mul_right _ _)
    rw [he, map_zero]

/-- No inversion of m, and no requirement that R be a domain. -/
def terminalEquiv (hx : x^m = 0) :
    (R ⧸ Ideal.span {m * x^(m-1)}) ≃ₗ[R] (edge x m).Cotangent :=
  (Submodule.quotEquivOfEq _ _ (tangent_kernel hx).symm).trans
    ((tangent x m).quotKerEquivOfSurjective (tangent_onto hx))

end ChromaticTail

end
end CommutingLifts
