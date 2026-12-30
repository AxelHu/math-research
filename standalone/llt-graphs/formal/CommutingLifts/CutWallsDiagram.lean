module
public import CommutingLifts.CutWallsTriangular
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The graded wall sequence as a sequence of actual quotient spaces
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CutWalls

open Finset
open scoped Classical

namespace Diagram

open LinearMap
variable {K M P N Q : Type*} [Field K] [AddCommGroup M] [AddCommGroup P]
    [AddCommGroup N] [AddCommGroup Q]
    [Module K M] [Module K P] [Module K N] [Module K Q]

structure Square (f : M →ₗ[K] P) (g : N →ₗ[K] Q) (d : M →ₗ[K] N) (D : P →ₗ[K] Q) :
    Prop where
  comm : ∀ m, D (f m) = g (d m)
  marked : Function.Surjective d
  ordinary : Function.Surjective D

variable {f : M →ₗ[K] P} {g : N →ₗ[K] Q} {d : M →ₗ[K] N} {D : P →ₗ[K] Q}
   (s : Square f g d D)

def smaller (f : M →ₗ[K] P) (d : M →ₗ[K] N) (D : P →ₗ[K] Q) :
    Submodule K (ker D) :=
  ((ker d).map f).comap (ker D).subtype

def inclusion (f : M →ₗ[K] P) (d : M →ₗ[K] N) (D : P →ₗ[K] Q) :
    ((ker D) ⧸ smaller f d D) →ₗ[K] (P ⧸ range f) :=
  (smaller f d D).liftQ ((range f).mkQ.comp (ker D).subtype) (by
    rintro x ⟨y, _, hy⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, hy⟩)

def leading (s : Square f g d D) : (P ⧸ range f) →ₗ[K] (Q ⧸ range g) :=
  (range f).liftQ ((range g).mkQ.comp D) (by
    rintro _ ⟨y, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨d y, (s.comm y).symm⟩)

theorem onto : Function.Surjective (leading s) := by
  intro z
  obtain ⟨q, rfl⟩ := (range g).mkQ_surjective z
  obtain ⟨p, rfl⟩ := s.ordinary q
  exact ⟨(range f).mkQ p, rfl⟩

theorem exact : Function.Exact (inclusion f d D) (leading s) := by
  intro z
  obtain ⟨x, rfl⟩ := (range f).mkQ_surjective z
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (Submodule.Quotient.mk_eq_zero (range g)).mp
      (show (range g).mkQ (D x) = 0 from h)
    obtain ⟨m, rfl⟩ := s.marked n
    have hz : x - f m ∈ ker D := by rw [mem_ker, map_sub, s.comm, hn, sub_self]
    refine ⟨(smaller f d D).mkQ ⟨x - f m, hz⟩, ?_⟩
    change (range f).mkQ (x - f m) = _
    have ht : (range f).mkQ (f m) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨m, rfl⟩
    rw [map_sub, ht, sub_zero]
  · rintro ⟨w, he⟩
    obtain ⟨y, rfl⟩ := (smaller f d D).mkQ_surjective w
    rw [← he]
    change (range g).mkQ (D y) = 0
    rw [show D y = 0 from y.property, map_zero]

include s in
theorem inject (lift : (ker f).map d = ker g) :
    Function.Injective (inclusion f d D) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro w
  obtain ⟨x, rfl⟩ := (smaller f d D).mkQ_surjective w
  intro hw
  obtain ⟨m, hm⟩ := (Submodule.Quotient.mk_eq_zero (range f)).mp
      (show (range f).mkQ x = 0 from hw)
  have hy : d m ∈ ker g := by
    rw [mem_ker, ← s.comm, hm]
    exact x.property
  rw [← lift] at hy
  obtain ⟨n, hn, hd⟩ := hy
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨m - n, ?_, ?_⟩
  · change m - n ∈ ker d
    rw [mem_ker, map_sub, hd, sub_self]
  · rw [map_sub, hm, show f n = 0 from hn, sub_zero]
    rfl

end Diagram

end CutWalls

end
end CommutingLifts
