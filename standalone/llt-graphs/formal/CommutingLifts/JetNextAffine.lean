module
public import CommutingLifts.JetNextContraction
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Tactic.Abel

/-!
# Separating the two terms on each three-block orbit using the full translation formula
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace JetNext

open Finset
open scoped Classical

namespace Blocks
variable {I V K : Type*} [LinearOrder I] [Fintype I] [AddCommGroup V] [CommRing K] [Module K V]

/-- A unipotent translation, given by its finite Taylor expansion on each vector.
Only the first two scalar coefficients are used. -/
def Taylor (K : Type*) [CommRing K] [Module K V] (D : V → V) (R : AddMonoid.End V) : Prop :=
  ∀ v : V, ∃ (n : ℕ) (a : ℕ → K),
    R v = v + D v + ∑ k ∈ range n, a k • D^[k+2] v

lemma Taylor.affine {D : V → V} {R : AddMonoid.End V} (h : Taylor K D R)
    (hz : D 0 = 0) {v : V} (hs : D (D v) = 0) : R v = v + D v := by
  obtain ⟨n,a,e⟩ := h v
  rw [e, sum_eq_zero, add_zero]
  intro k _
  rw [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one, hs,
    Function.iterate_fixed hz, smul_zero]

lemma Taylor.fixed {D : V → V} {R : AddMonoid.End V} (h : Taylor K D R)
    {v : V} (hz : D 0 = 0) (hs : D v = 0) : R v = v := by
  rw [h.affine hz (by rw [hs, hz]), hs, add_zero]

omit [LinearOrder I] in
lemma exp_zero (op : I → I → AddMonoid.End V) (T : Matrix I I K) :
    expansion K op T 0 = 0 := by
  simp [expansion]

namespace Action
variable (op : Action I V) (g : V)

/-- Data along upper triangular translations. -/
structure Orbit (K : Type*) [CommRing K] [Module K V] where
  a : Matrix I I K → AddMonoid.End V
  b : Matrix I I K → AddMonoid.End V
  c : Matrix I I K → AddMonoid.End V
  C : Matrix I I K → V → V
  ha : ∀ T, Upper T → Taylor K (expansion K op.A T) (a T)
  hb : ∀ S, Upper S → Taylor K (expansion K op.B S) (b S)
  hc : ∀ Z, Upper Z → Taylor K (C Z) (c Z)
  hz : ∀ Z, C Z 0 = 0
  linear : ∀ k l (z : K) v, op.B k l (z • v) = z • op.B k l v
  base : op.Input g
  aa : ∀ T, Upper T → expansion K op.A T (expansion K op.A T g) = 0
  ca : ∀ Z T, Upper Z → Upper T → C Z (expansion K op.A T g) = 0
  bba : ∀ S T, Upper S → Upper T →
    expansion K op.B S (expansion K op.B S (expansion K op.A T g)) = 0

variable {op g}
namespace Orbit
variable (o : Orbit op g K)

def value (T S Z : Matrix I I K) := o.b S (o.c Z (o.a T g))

theorem affine {T S Z : Matrix I I K} (ht : Upper T) (hs : Upper S) (hz : Upper Z) :
    o.value T S Z =
      o.b S (o.c Z g) + (expansion K op.A T g + op.phi g (T*S)) := by
  unfold value
  rw [(o.ha T ht).affine (exp_zero _ _) (o.aa T ht), map_add, map_add,
      (o.hc Z hz).fixed (o.hz Z) (o.ca Z T hz ht),
      (o.hb S hs).affine (exp_zero _ _) (o.bba S T hs ht),
      factor o.base ht hs o.linear]

/-- The left term is independent of the first edge. -/
def first (S Z : Matrix I I K) := o.b S (o.c Z g) + op.phi g Z

/-- The right term is invariant under the second edge. -/
def second (op : Action I V) (g : V) (T S Z : Matrix I I K) :=
  expansion K op.A T g + op.phi g (T*S-Z)

theorem decompose {T S Z : Matrix I I K} (ht : Upper T) (hs : Upper S) (hz : Upper Z) :
    o.value T S Z = o.first S Z + second op g T S Z := by
  rw [o.affine ht hs hz]
  unfold first second
  rw [phi_sub]
  abel

theorem right_fixed (op : Action I V) (g : V) (T S Z H : Matrix I I K) :
    second op g T (S + H) (Z + T * H) = second op g T S Z := by
  unfold second
  rw [mul_add, add_sub_add_right_eq_sub]
end Orbit
end Action
end Blocks

end JetNext

end
end CommutingLifts
