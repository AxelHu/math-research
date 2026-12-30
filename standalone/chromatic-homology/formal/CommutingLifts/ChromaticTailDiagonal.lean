module
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Diagonal ideals over a truncated polynomial algebra
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ChromaticTail

open Finset
open scoped Classical

open Polynomial

variable {R : Type*} [CommRing R]

/-- Over a base with a specified x^m=0, this is the algebra obtained
by adjoining the variable of the other end of the edge. -/
abbrev Trunc (R : Type*) [CommRing R] (n : ℕ) := AdjoinRoot ((X : R[X]) ^ n)

def Y (R : Type*) [CommRing R] (n : ℕ) : Trunc R n :=
  AdjoinRoot.root (X ^ n : R[X])

lemma Y_nil (R : Type*) [CommRing R] (n : ℕ) : Y R n ^ n = 0 := by
  simpa only [map_pow, AdjoinRoot.mk_X, Y] using
    (AdjoinRoot.mk_self (f := (X : R[X]) ^ n))

def diagonal (x : R) (m : ℕ) : R[X] :=
  ∑ i ∈ range m, X ^ i * C x ^ (m - 1 - i)

lemma diagonal_factor {m : ℕ} {x : R} (hx : x^m = 0) :
    (X - C x) * diagonal x m = X ^ m := by
  rw [mul_comm, diagonal, geom_sum₂_mul, ← map_pow, hx, map_zero, sub_zero]

lemma diagonal_value (x : R) (m : ℕ) : (diagonal x m).eval x = m * x^(m-1) := by
  simpa only [diagonal, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C] using
    (geom_sum₂_self x m)

def difference (x : R) (n : ℕ) : Trunc R n := AdjoinRoot.mk (X^n) (X - C x)

def relation (x : R) (m n : ℕ) : Trunc R n := AdjoinRoot.mk (X^n) (diagonal x m)

lemma difference_eq (x : R) (n : ℕ) :
    difference x n = Y R n - algebraMap R _ x := by
  rw [difference, map_sub, AdjoinRoot.mk_X]
  rfl

lemma difference_mul_relation {x : R} {m n : ℕ} (hx : x^m = 0) (hn : n ≤ m) :
    difference x n * relation x m n = 0 := by
  rw [difference, relation, ← map_mul, diagonal_factor hx, AdjoinRoot.mk_eq_zero]
  exact pow_dvd_pow _ hn

/-- Identify the diagonal quotient by evaluation at x. -/
def fold {x : R} {m : ℕ} (hx : x ^ m = 0) : Trunc R m →ₐ[R] R :=
  AdjoinRoot.liftAlgHom (X^m) (Algebra.ofId R R) x (by simp [hx])

@[simp] lemma fold_mk {x : R} {m : ℕ} (hx : x ^ m = 0) (p : R[X]) :
    fold hx (AdjoinRoot.mk (X^m) p) = p.eval x := by
  rw [fold, AdjoinRoot.liftAlgHom_mk]
  rfl

lemma fold_relation {x : R} {m : ℕ} (hx : x ^ m = 0) :
    fold hx (relation x m m) = m * x^(m-1) := by
  rw [relation, fold_mk, diagonal_value]

lemma fold_zero_iff {x : R} {m : ℕ} (hx : x ^ m = 0) (p : Trunc R m) :
    fold hx p = 0 ↔ difference x m ∣ p := by
  constructor
  · obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective p
    rw [fold_mk]
    intro hf
    obtain ⟨g, rfl⟩ := dvd_iff_isRoot.mpr (show f.IsRoot x from hf)
    rw [map_mul, difference]
    exact dvd_mul_right _ _
  · rintro ⟨q, rfl⟩
    rw [map_mul, difference, fold_mk, eval_sub, eval_X, eval_C, sub_self, zero_mul]

/-- Cancellation over the polynomial ring is valid even over a base
with zero divisors. The factor we cancel is monic. -/
lemma edge_kernel {x : R} {m : ℕ} (hx : x ^ m = 0) (p : Trunc R m) :
    difference x m * p = 0 ↔ relation x m m ∣ p := by
  constructor
  · obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective p
    rw [difference, ← map_mul, AdjoinRoot.mk_eq_zero]
    rintro ⟨g, hg⟩
    rw [← diagonal_factor hx] at hg
    rw [mul_assoc] at hg
    have he : f = diagonal x m * g := (monic_X_sub_C x).isRegular.left hg
    rw [he, map_mul, relation]
    exact dvd_mul_right _ _
  · rintro ⟨q, rfl⟩
    rw [← mul_assoc, difference_mul_relation hx le_rfl, zero_mul]

end ChromaticTail

end
end CommutingLifts
