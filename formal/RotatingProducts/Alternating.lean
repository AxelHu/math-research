import RotatingProducts.Descent
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Algebra.BigOperators.Fin

/-! Exterior vectors viewed as alternating forms on the dual. Each
row of an inverse basis matrix is one covector. -/

noncomputable section

namespace RotatingProducts

open Finset

abbrev Square (𝕜 : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) 𝕜

/-- An exterior vector of degree k+1, evaluated on tuples of covectors. -/
abbrev Exterior (𝕜 : Type*) [NormedField 𝕜] (n k : ℕ) :=
  (Fin n → 𝕜) [⋀^Fin (k + 1)]→ₗ[𝕜] 𝕜

variable {𝕜 : Type*} [NormedField 𝕜] {n k : ℕ}

/-- Coordinates after applying the matrix B to the exterior vector. -/
def exteriorEntry (v : Exterior 𝕜 n k) (B : Square 𝕜 n) : ArrayOf 𝕜 n k :=
  fun i I => v fun t => B (Fin.cons (α := fun _ => Fin n) i I t)

/-- Compatibility of the alternating form with a change of basis. -/
theorem exterior_product (v : Exterior 𝕜 n k) (R B : Square 𝕜 n) :
    exteriorEntry v (R * B) = transform R (exteriorEntry v B) := by
  funext i I
  let J : Fin (k + 1) → Fin n := Fin.cons i I
  have expand : (fun t => (R * B) (J t)) =
      fun t => ∑ a, (R (J t) a) • B a := by
    funext t j
    simp [Matrix.mul_apply, sum_apply]
  change v.toMultilinearMap (fun t => (R * B) (J t)) = _
  rw [expand, MultilinearMap.map_sum]
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) => Fin n)).sum_comp]
  rw [Fintype.sum_prod_type]
  unfold transform
  refine sum_congr rfl ?_
  intro a _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro L _
  rw [MultilinearMap.map_smul_univ, Fin.prod_univ_succ]
  simp only [J, Fin.cons_zero, Fin.cons_succ, Fin.consEquiv_apply, smul_eq_mul,
    mul_assoc, powerEntry]
  rfl

theorem exterior_distinct (v : Exterior 𝕜 n k) (B : Square 𝕜 n)
    (i : Fin n) (I : Row n k) (hn : exteriorEntry v B i I ≠ 0) :
    Function.Injective I := by
  intro a b he
  by_contra hab
  apply hn
  apply v.map_eq_zero_of_eq _ (i := a.succ) (j := b.succ)
  · simp [he]
  · exact fun h => hab (Fin.succ_injective _ h)

theorem exterior_no_repeat (v : Exterior 𝕜 n k) (B : Square 𝕜 n)
    (i : Fin n) (I : Row n k) (hn : exteriorEntry v B i I ≠ 0) (t : Fin k) :
    I t ≠ i := by
  intro h
  apply hn
  apply v.map_eq_zero_of_eq _ _ (Fin.succ_ne_zero t)
  simp [h]

theorem exterior_move (v : Exterior 𝕜 n k) (B : Square 𝕜 n)
    (i : Fin n) (I : Row n k) (t : Fin k) :
    ∃ J, ‖exteriorEntry v B (I t) J‖ = ‖exteriorEntry v B i I‖ := by
  let p : Fin (k + 1) → Fin n := Fin.cons i I
  let σ := Equiv.swap t.succ 0
  let q := p ∘ σ
  have hq : q 0 = I t := by simp [q, p, σ]
  refine ⟨Fin.tail q, ?_⟩
  unfold exteriorEntry
  rw [← hq, Fin.cons_self_tail]
  change ‖v ((fun r => B (p r)) ∘ σ)‖ = ‖v fun r => B (p r)‖
  rw [v.map_swap _ (Fin.succ_ne_zero t), norm_neg]

/-- An exact formula for diagonal action, including repeated indices. -/
theorem exterior_diagonal (v : Exterior 𝕜 n k) (B : Square 𝕜 n)
    (d : Fin n → 𝕜) (i : Fin n) (I : Row n k) :
    exteriorEntry v (Matrix.diagonal d * B) i I =
      (d i * ∏ t, d (I t)) * exteriorEntry v B i I := by
  let J : Fin (k + 1) → Fin n := Fin.cons i I
  have e : (fun t => (Matrix.diagonal d * B) (J t)) = fun t => d (J t) • B (J t) := by
    funext t j
    simp [Matrix.diagonal_mul]
  change v.toMultilinearMap (fun t => (Matrix.diagonal d * B) (J t)) = _
  rw [e, MultilinearMap.map_smul_univ, Fin.prod_univ_succ]
  simp only [J, Fin.cons_zero, Fin.cons_succ, smul_eq_mul]
  rfl

end RotatingProducts
