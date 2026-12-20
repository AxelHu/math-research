import RotatingProducts.PivotCharts.Sorted
import RotatingProducts.Uniform

/-! Exterior norms are measured by actual minors. Quantifying over
ordered tuples allows repeated indices, which give zero minors. -/

noncomputable section

namespace PivotCharts

open Matrix RotatingProducts Finset

variable {K : Type*} [NormedField K] {n : ℕ} {k : Fin n}
  {A B : Square K n} {b C : ℝ}

/-- Upper bound on all exterior entries of degree k+1. -/
def MinorBound (A : Square K n) (k : Fin n) (b : ℝ) : Prop :=
  ∀ I J : Row n (k.val + 1), ‖(A.submatrix I J).det‖ ≤ b

/-- A minor on columns J evaluates the alternating form selecting J. -/
def columns (K : Type*) [NormedField K] {l : ℕ} (J : Row n (l + 1)) : Exterior K n l :=
  detRowAlternating.compLinearMap (LinearMap.funLeft K K J)

theorem minor_coeff (I J : Row n (k.val + 1)) :
    coeff (columns K J) A I = (A.submatrix I J).det := rfl

theorem MinorBound.left (h : MinorBound A k b) (hb : 0 ≤ b)
    (hc : 0 ≤ C) (hB : BoundedEntries B C) :
    MinorBound (B * A) k (scaleCost n C * b) := by
  intro I J
  let v := columns K J
  have aux (i L) : ‖exteriorEntry v A i L‖ * (1 : ℝ) ≤ b := by
    rw [mul_one]
    exact h (Fin.cons i L) J
  have e := transform_bound (k := k) hc hB _ zero_le_one hb aux (I 0) (Fin.tail I)
  rw [← exterior_product, mul_one] at e
  unfold exteriorEntry at e
  rw [Fin.cons_self_tail] at e
  exact e

theorem MinorBound.transpose (h : MinorBound A k b) :
    MinorBound A.transpose k b := by
  intro I J
  rw [← transpose_submatrix, det_transpose]
  exact h J I

theorem MinorBound.right (h : MinorBound A k b) (hb : 0 ≤ b)
    (hc : 0 ≤ C) (hB : BoundedEntries B C) :
    MinorBound (A * B) k (scaleCost n C * b) := by
  have hT : BoundedEntries B.transpose C := fun i j => hB j i
  have e := (h.transpose.left hb hc hT).transpose
  rwa [← transpose_mul, transpose_transpose] at e

theorem MinorBound.both {D : Square K n} (h : MinorBound A k b) (hb : 0 ≤ b)
    (hc : 0 ≤ C) (hB : BoundedEntries B C) (hD : BoundedEntries D C) :
    MinorBound (B * A * D) k (scaleCost n C ^ 2 * b) := by
  rw [pow_two, mul_assoc (scaleCost n C)]
  exact (h.left hb hc hB).right
    (mul_nonneg (zero_le_one.trans (scaleCost_one hc)) hb) hc hD

end PivotCharts
