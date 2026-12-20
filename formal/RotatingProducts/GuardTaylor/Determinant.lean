import RotatingProducts.GuardTaylor.Shift
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Determinant certificate for a degree bound at one specialization.
A single regular row suffices, even when the polynomial matrix has
many distinct eigenbranches. -/

noncomputable section

namespace GuardTaylor

open Finset MvPolynomial Matrix

variable {σ K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] {H : ℕ}

theorem determinant_degree (M : Matrix ι ι (MvPolynomial σ K))
    (h : ∀ i j, (M i j).totalDegree ≤ H) :
    M.det.totalDegree ≤ Fintype.card ι * H := by
  rw [Matrix.det_apply]
  apply (totalDegree_finset_sum _ _).trans
  refine Finset.sup_le ?_
  intro π _
  rw [Units.smul_def]
  apply (totalDegree_smul_le _ _).trans
  apply (totalDegree_finset_prod _ _).trans
  calc
    _ ≤ ∑ _i : ι, H := sum_le_sum fun _ _ => h _ _
    _ = _ := by simp

/-- If a row with a unit coordinate maps to a multiple of z, the
determinant is a multiple of z. This argument is purely algebraic. -/
theorem determinant_factor {R : Type*} [CommRing R]
    (M : Matrix ι ι R) (v u : ι → R) (z : R) (e : ι)
    (he : v e = 1) (h : v ᵥ* M = z • u) :
    M.det = z * (u ᵥ* M.adjugate) e := by
  have hm := congrArg (fun w : ι → R => (w ᵥ* M.adjugate) e) h
  simp only [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, smul_vecMul,
    Pi.smul_apply, smul_eq_mul, he, mul_one] at hm
  exact hm

/-- Polynomial numerator data on a chosen branch. For a cleared
multiplication matrix, v is the power basis evaluated at that branch.
The row u can absorb any scalar denominator used in clearing. -/
structure Certificate (ι : Type*) [Fintype ι] [DecidableEq ι]
    (ξ : σ → K) (H : ℕ) (z : MvPowerSeries σ K) where
  M : Matrix ι ι (MvPolynomial σ K)
  nonzero : M.det ≠ 0
  height : ∀ i j, (M i j).totalDegree ≤ H
  v : ι → MvPowerSeries σ K
  u : ι → MvPowerSeries σ K
  e : ι
  unit : v e = 1
  row : v ᵥ* (expansion ξ).mapMatrix M = z • u

theorem Certificate.order_bound {ξ : σ → K} {s : ℕ} {z : MvPowerSeries σ K}
    (w : Certificate ι ξ H z) (hz : Below s z) :
    s ≤ Fintype.card ι * H := by
  have he := determinant_factor _ _ _ _ _ w.unit w.row
  rw [← RingHom.map_det] at he
  exact (degree_obstruction w.nonzero he hz).trans (determinant_degree w.M w.height)

end GuardTaylor
