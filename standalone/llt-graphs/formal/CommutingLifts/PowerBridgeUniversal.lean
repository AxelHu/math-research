module
public import CommutingLifts.PowerBridgeVariables

/-!
# Left and right tests on the universal row and column
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PowerBridge

open Finset
open scoped Classical

namespace Charts

open MvPolynomial Corner

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ] (M : ι → κ → R)

abbrev Space (ι κ R : Type*) [CommRing R] := MvPolynomial (ι ⊕ κ) R

def U (i : ι) : Space ι κ R := X (Sum.inl i)
def V (j : κ) : Space ι κ R := X (Sum.inr j)

def coeffs (i : ι) (j : κ) : Space ι κ R := C (M i j)

def left (j : κ) := row (coeffs M) U j
def right (i : ι) := col (coeffs M) V i
def pairing := phi (coeffs M) U V

omit [Fintype κ] in
theorem left_var (i : ι) (j : κ) :
    translate (Sum.inl i) (left M j) =
    Polynomial.C (left M j) + Polynomial.C (coeffs M i j) * Polynomial.X := by
  simp only [left, row, coeffs, U, map_sum, map_mul, on_coeff, on_var, Sum.inl.injEq,
    add_mul, ite_mul, zero_mul, sum_add_distrib]
  rw [sum_ite_eq' univ i]
  simp only [mem_univ, ite_true]
  rw [mul_comm Polynomial.X]

omit [Fintype ι] in
theorem right_var (i a : ι) :
    translate (Sum.inl i) (right M a) = Polynomial.C (right M a) := by
  simp [right, col, coeffs, V]

theorem pair_var (j : κ) :
    translate (Sum.inr j) (pairing M) =
    Polynomial.C (pairing M) + Polynomial.C (left M j) * Polynomial.X := by
  have hs (k : κ) : translate (Sum.inr j) (left M k) = Polynomial.C (left M k) := by
    simp [left, row, coeffs, U]
  unfold pairing phi
  simp only [map_sum, map_mul, show row (coeffs M) U = left M from rfl, hs, V, on_var,
    Sum.inr.injEq, mul_add, mul_ite, mul_zero, sum_add_distrib]
  rw [sum_ite_eq' univ j]
  simp

theorem fix_right (i : ι) (p : Space ι κ R)
    (hp : p ∈ Ideal.span (Set.range (right M))) :
    (translate (Sum.inl i) p).map (Ideal.Quotient.mk
      (Ideal.span (Set.range (right M)))) = 0 := by
  let J := Ideal.span (Set.range (right M))
  let f := Ideal.Quotient.mk J
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [map_sum]
  change Polynomial.mapRingHom f _ = 0
  rw [map_sum]
  apply sum_eq_zero
  intro a _
  have he : f (right M a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_range_self a))
  rw [map_mul, right_var]
  change Polynomial.map f _ = 0
  rw [Polynomial.map_mul, Polynomial.map_C, he, map_zero, mul_zero]

end Charts

end PowerBridge

end
end CommutingLifts
