import RotatingProducts.Bounds

/-! Diagonal factorizations and the inverse exterior test. -/

noncomputable section

namespace RotatingProducts

open Finset

variable {n : ℕ} {𝕜 : Type*} [NormedField 𝕜] {C : ℝ}

/-- A diagonal factorization Q D P⁻¹. The inverse bases are supplied
explicitly, so this works over any normed field. -/
structure Chart (𝕜 : Type*) [NormedField 𝕜] (n : ℕ) where
  P : Square 𝕜 n
  P' : Square 𝕜 n
  Q : Square 𝕜 n
  Q' : Square 𝕜 n
  d : Fin n → 𝕜
  pp' : P * P' = 1
  p'p : P' * P = 1
  qq' : Q * Q' = 1
  q'q : Q' * Q = 1
  nz : ∀ i, d i ≠ 0
  order : Antitone (fun i => ‖d i‖)

namespace Chart

variable (X : Chart 𝕜 n)

def matrix : Square 𝕜 n := X.Q * Matrix.diagonal X.d * X.P'

def inverse : Square 𝕜 n := X.P * Matrix.diagonal (fun i => (X.d i)⁻¹) * X.Q'

theorem inverse_matrix : X.inverse * X.matrix = 1 := by
  unfold inverse matrix
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ X.Q', X.q'q, mul_one,
      Matrix.mul_assoc X.P, Matrix.diagonal_mul_diagonal]
  simp only [inv_mul_cancel₀ (X.nz _), Matrix.diagonal_one, mul_one, X.pp']

theorem matrix_inverse : X.matrix * X.inverse = 1 := by
  unfold inverse matrix
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ X.P', X.p'p, mul_one,
      Matrix.mul_assoc X.Q, Matrix.diagonal_mul_diagonal]
  simp only [mul_inv_cancel₀ (X.nz _), Matrix.diagonal_one, mul_one, X.qq']

def scale (i : Fin n) := ‖X.d i‖

theorem scale_pos (i : Fin n) : 0 < X.scale i := norm_pos_iff.mpr (X.nz i)

/-- Product of the first l expansion factors. -/
def mass (l : ℕ) : ℝ := ∏ i ∈ univ.filter (fun i : Fin n => i.val < l), X.scale i

theorem mass_pos (l : ℕ) : 0 < X.mass l := prod_pos fun i _ => X.scale_pos i

theorem mass_cut (k : Fin n) :
    X.mass (k.val + 1) = X.scale k * ∏ i ∈ Iio k, X.scale i := by
  have he : univ.filter (fun i : Fin n => i.val < k.val + 1) = insert k (Iio k) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_Iio]
    omega
  unfold mass
  rw [he, prod_insert (by simp)]

theorem mass_step (k : Fin n) :
    X.mass (k.val + 1) = X.scale k * X.mass k.val := by
  rw [mass_cut]
  have he : univ.filter (fun i : Fin n => i.val < k.val) = Iio k := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def]
  unfold mass
  rw [he]

/-- Entry bounds for both bases and their inverses. -/
structure Bounded (C : ℝ) : Prop where
  P : BoundedEntries X.P C
  P' : BoundedEntries X.P' C
  Q : BoundedEntries X.Q C
  Q' : BoundedEntries X.Q' C

/-- The output vector passes the inverse test for the full matrix. -/
def InverseTest (C : ℝ) (k : Fin n) (v : Exterior 𝕜 n k.val) : Prop :=
  ∀ i I, ‖exteriorEntry v X.inverse i I‖ * X.mass (k.val + 1) ≤ C

end Chart

/-- Cost for a pivot normalization and one change of basis. -/
def testCost (n : ℕ) (C : ℝ) := scaleCost n C * (scaleCost n C * C)

theorem testCost_nonneg (hc : 0 ≤ C) : 0 ≤ testCost n C := by
  have h : 0 ≤ scaleCost n C := zero_le_one.trans (scaleCost_one hc)
  exact mul_nonneg h (mul_nonneg h hc)

theorem Chart.normalized {X : Chart 𝕜 n} (hc : 0 ≤ C) (hX : X.Bounded C)
    {k : Fin n} {v : Exterior 𝕜 n k.val} (hv : X.InverseTest C k v)
    {c : 𝕜} (hpivot : ‖c‖ ≤ scaleCost n C) :
    ScaledBound X.scale (testCost n C) k (exteriorEntry (c • v) X.Q') := by
  refine ⟨exterior_distinct _ _, ?_⟩
  have hsc : 0 ≤ scaleCost n C := zero_le_one.trans (scaleCost_one hc)
  have aux (i I) : ‖exteriorEntry (c • v) X.inverse i I‖ * X.mass (k.val + 1)
      ≤ scaleCost n C * C := by
    change ‖c * exteriorEntry v X.inverse i I‖ * _ ≤ _
    rw [norm_mul, mul_assoc]
    exact mul_le_mul hpivot (hv i I)
      (mul_nonneg (norm_nonneg _) (X.mass_pos _).le) hsc
  intro i I
  have h := transform_bound hc hX.P' _ (X.mass_pos _).le (mul_nonneg hsc hc) aux i I
  have hdiag : X.P' * X.inverse = Matrix.diagonal (fun a => (X.d a)⁻¹) * X.Q' := by
    unfold Chart.inverse
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, X.p'p, one_mul]
  rw [← exterior_product, hdiag, exterior_diagonal, norm_mul, norm_mul, norm_inv,
      norm_prod, X.mass_cut] at h
  simp only [norm_inv, prod_inv_distrib, ← mul_inv] at h
  have hp : 0 < ‖X.d i‖ * ∏ t, ‖X.d (I t)‖ :=
    mul_pos (X.scale_pos _) (prod_pos fun _ _ => X.scale_pos _)
  rw [← div_eq_inv_mul, div_mul_eq_mul_div, div_le_iff₀ hp] at h
  exact h

end RotatingProducts
