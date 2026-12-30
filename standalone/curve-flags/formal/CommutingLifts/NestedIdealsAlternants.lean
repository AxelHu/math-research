module

public import CommutingLifts.NestedIdealsIndependent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Alternant ideals after translating the marked point to zero

The columns of a determinant are bivariate monomials. The marked
alternant ideal uses positive-degree columns. Its row at i vanishes
modulo (xᵢ,yᵢ), whereas either kind of determinant has equal rows
modulo a pair ideal. This gives the required orders of the product
ideal before any selections.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

def pairIdeal (i j : ι) (R : Type*) [CommRing R] : Ideal (XYRing ι R) :=
  Ideal.span {X i - X j, C (X i) - C (X j)}

theorem pair_x (i j : ι) : X i - X j ∈ pairIdeal i j R :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem pair_y (i j : ι) : C (X i) - C (X j) ∈ pairIdeal i j R :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

variable [Fintype ι]

def alternant (R : Type*) [CommRing R] (f : ι → ℕ × ℕ) : XYRing ι R :=
  Matrix.det (Matrix.of fun i j : ι => X i ^ (f j).1 * C (X i) ^ (f j).2)

theorem alternant_pair {i j : ι} (hij : i ≠ j) (f : ι → ℕ × ℕ) :
    alternant R f ∈ pairIdeal i j R := by
  let π := Ideal.Quotient.mk (pairIdeal i j R)
  have hx : π (X i) = π (X j) := Ideal.Quotient.eq.mpr (pair_x _ _)
  have hy : π (C (X i)) = π (C (X j)) := Ideal.Quotient.eq.mpr (pair_y _ _)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  refine (RingHom.map_det (R := XYRing ι R) (S := XYRing ι R ⧸ pairIdeal i j R)
    π (Matrix.of fun i j : ι =>
    X i ^ (f j).1 * C (X i) ^ (f j).2)).trans ?_
  apply Matrix.det_zero_of_row_eq hij
  funext k
  change π (X i ^ (f k).1 * C (X i) ^ (f k).2) =
    π (X j ^ (f k).1 * C (X j) ^ (f k).2)
  rw [map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hx,hy]

theorem alternant_marked (i : ι) {f : ι → ℕ × ℕ}
    (hf : ∀ j, 0 < (f j).1 + (f j).2) : alternant R f ∈ marked i R := by
  let π := Ideal.Quotient.mk (marked i R)
  have hx : π (X i) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))
  have hy : π (C (X i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  refine (RingHom.map_det (R := XYRing ι R) (S := XYRing ι R ⧸ marked i R)
    π (Matrix.of fun i j : ι =>
    X i ^ (f j).1 * C (X i) ^ (f j).2)).trans ?_
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  change π (X i ^ (f j).1 * C (X i) ^ (f j).2) = 0
  rw [map_mul,map_pow,map_pow,hx,hy,← pow_add,zero_pow (Nat.ne_of_gt (hf j))]

def ordinary (ι R : Type*) [Fintype ι] [CommRing R] : Ideal (XYRing ι R) :=
  Ideal.span (Set.range (alternant R))

def positive (ι R : Type*) [Fintype ι] [CommRing R] : Ideal (XYRing ι R) :=
  Ideal.span {P | ∃ f : ι → ℕ × ℕ, (∀ j, 0 < (f j).1 + (f j).2) ∧ alternant R f = P}

def productIdeal (ι R : Type*) [Fintype ι] [CommRing R] (a h : ℕ) : Ideal (XYRing ι R) :=
  positive ι R ^ a * ordinary ι R ^ (h-a)

private theorem power_mono {A : Type*} [CommRing A] {I J : Ideal A}
    (h : I ≤ J) (k : ℕ) : I ^ k ≤ J ^ k := by
  induction k with
  | zero => rw [pow_zero,pow_zero]
  | succ k ih => rw [pow_succ,pow_succ]; exact Ideal.mul_mono ih h

theorem product_marked (a h : ℕ) (i : ι) :
    productIdeal ι R a h ≤ marked i R ^ a := by
  refine Ideal.mul_le_left.trans (power_mono (Ideal.span_le.mpr ?_) a)
  rintro _ ⟨f,hf,rfl⟩
  exact alternant_marked i hf

theorem product_pair (a h : ℕ) (ha : a ≤ h) {i j : ι} (hij : i ≠ j) :
    productIdeal ι R a h ≤ pairIdeal i j R ^ h := by
  have hp : positive ι R ≤ pairIdeal i j R := by
    apply Ideal.span_le.mpr
    rintro _ ⟨f,_,rfl⟩
    exact alternant_pair hij f
  have ho : ordinary ι R ≤ pairIdeal i j R := by
    apply Ideal.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact alternant_pair hij f
  have e := Ideal.mul_mono (power_mono hp a) (power_mono ho (h-a))
  rw [← pow_add,Nat.add_sub_of_le ha] at e
  exact e

end
end CommutingLifts.NestedIdeals
