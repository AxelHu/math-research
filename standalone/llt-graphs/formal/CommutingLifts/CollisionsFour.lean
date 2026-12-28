module
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The four-box obstruction over an arbitrary finite ordered alphabet
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

namespace Four

variable {I R : Type*} [LinearOrder I] [Fintype I] [CommRing R]

/-- The inversion weight is 1 + (q - 1) times this indicator. -/
def inversion (i j : I) : R := if i > j then 1 else 0

variable (x : I → R)

def first : R := ∑ i, x i

def incoming (j : I) : R := ∑ i, x i * inversion i j

def outgoing (j : I) : R := ∑ k, x k * inversion j k

def second : R := ∑ j, x j * incoming x j

def third : R := ∑ j, x j * incoming x j * outgoing x j

def weight (q : R) (i j : I) : R := if i > j then q else 1

def edge (q : R) : R := ∑ j, x j * ∑ i, x i * weight q i j

def path (q : R) : R :=
  ∑ j, x j * (∑ i, x i * weight q i j) * ∑ k, x k * weight q j k

omit [Fintype I] in
theorem weight_eq (q : R) (i j : I) :
    weight q i j = 1 + (q-1) * inversion i j := by
  by_cases h : i > j <;> simp [weight, inversion, h]

theorem incoming_sum (q : R) (j : I) :
    ∑ i, x i * weight q i j = first x + (q-1) * incoming x j := by
  simp_rw [weight_eq, mul_add, mul_one, Finset.sum_add_distrib]
  unfold first incoming
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem outgoing_sum (q : R) (j : I) :
    ∑ k, x k * weight q j k = first x + (q-1) * outgoing x j := by
  simp_rw [weight_eq, mul_add, mul_one, Finset.sum_add_distrib]
  unfold first outgoing
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem reverse : ∑ j, x j * outgoing x j = second x := by
  unfold outgoing second incoming
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem edge_formula (q : R) :
    edge x q = first x ^ 2 + (q-1) * second x := by
  unfold edge
  simp_rw [incoming_sum, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← first, sq]
  unfold second
  rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem path_formula (q : R) :
    path x q = first x ^ 3 + 2 * (q-1) * first x * second x + (q-1)^2 * third x := by
  have aux (j : I) : x j * (first x + (q-1)*incoming x j) *
      (first x + (q-1)*outgoing x j) =
      first x ^ 2 * x j +
      ((q-1)*first x) * (x j * incoming x j) +
      ((q-1)*first x) * (x j * outgoing x j) +
      (q-1)^2 * (x j * incoming x j * outgoing x j) := by ring
  unfold path
  simp_rw [incoming_sum, outgoing_sum, aux, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    reverse, ← second, ← first, ← third]
  ring

/-- Colors have sizes 2,1,1. Both incident pairs have one edge and an
isolated vertex. The remaining pair has no edge. -/
def numerator (q whole : R) : R :=
  whole - 2 * (edge x q * first x) * first x - first x ^ 2 * first x ^ 2 +
    2 * first x ^ 2 * first x * first x

theorem shared (q : R) :
    numerator x q (path x q * first x) = (q-1)^2 * (first x * third x) := by
  unfold numerator
  rw [path_formula, edge_formula]
  ring

theorem disjoint (q : R) :
    numerator x q (edge x q ^ 2) = (q-1)^2 * second x ^ 2 := by
  unfold numerator
  rw [edge_formula]
  ring

theorem different :
    let a := fun _ : Fin 2 => (1 : ℤ)
    numerator a 0 (path a 0 * first a) = 0 ∧
    numerator a 0 (edge a 0 ^ 2) = 1 := by
  intro a
  rw [shared, disjoint]
  simp only [a, first, third, second, incoming, outgoing, inversion, Fin.sum_univ_two]
  decide

end Four

end Collisions

end
end CommutingLifts
