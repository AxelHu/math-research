module
public import PriceMixed.Matrix
public import PriceMixed.Rank
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Extracting individual polar entries without a Kronecker product

Choose two directions in the test space. Translate both input blocks
by scalar vectors times these directions. The resulting interaction is
a scalar matrix with diagonal weights given by the selected entries of
the tested polar forms. Affine and constant terms cancel automatically.
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset Matrix
open scoped BigOperators

variable {K W I J L : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The polar convention allows constants and linear terms in Q. -/
def Polar (Q : W → K) (H : W →ₗ[K] (W →ₗ[K] K)) : Prop :=
  ∀ x y, Q (x + y) = Q x + Q y - Q 0 + H x y

theorem Polar.translate {Q : W → K} {H : W →ₗ[K] (W →ₗ[K] K)}
    (h : Polar Q H) (z x y : W) :
    Q (z + x + y) = Q (z + x) + (Q (z + y) - Q z) + H x y := by
  rw [h (z + x) y, map_add, LinearMap.add_apply, h z y]
  ring

/-- A scalar column of increments in a single chosen direction. -/
def line (a : W) (u : I → K) (i : I) : W := u i • a

section Algebra

variable [Fintype I]

theorem act_line (P : Matrix L I K) (a : W) (u : I → K) (j : L) :
    act P (line a u) j = (P *ᵥ u) j • a := by
  simp only [act_apply, line, Matrix.mulVec, dotProduct, sum_smul, mul_smul]

variable [Fintype J] [Fintype L] [DecidableEq L]

/-- Column indices come from the first block. Rows come from the second. -/
def entries (P : Matrix L I K) (N : Matrix L J K)
    (H : L → W →ₗ[K] (W →ₗ[K] K)) (a b : W) : Matrix J I K :=
  Nᵀ * (diagonal (fun j => H j a b) * P)

theorem entries_eval (P : Matrix L I K) (N : Matrix L J K)
    (H : L → W →ₗ[K] (W →ₗ[K] K)) (a b : W) (u : I → K) (v : J → K) :
    (entries P N H a b *ᵥ u) ⬝ᵥ v =
      ∑ j, H j (act P (line a u) j) (act N (line b v) j) := by
  rw [entries, ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec, ← mulVec_mulVec]
  unfold dotProduct
  refine sum_congr rfl fun j _ => ?_
  rw [act_line, act_line, map_smul, map_smul, LinearMap.smul_apply, mulVec_diagonal]
  simp only [smul_eq_mul]
  ring

/-- Sum of the output phase polynomials. The sign of conjugation can
be included in the polynomials themselves. -/
def output (P : Matrix L I K) (N : Matrix L J K)
    (Q : L → W → K) (d : L → W) (z : (I → W) × (J → W)) : K :=
  ∑ j, Q j (act P z.1 j + act N z.2 j + d j)

theorem output_translate (P : Matrix L I K) (N : Matrix L J K)
    {Q : L → W → K} {H : L → W →ₗ[K] (W →ₗ[K] K)} (h : ∀ j, Polar (Q j) (H j))
    (d : L → W) (z : (I → W) × (J → W)) (a b : W) (u : I → K) (v : J → K) :
    output P N Q d (z + (line a u, line b v)) =
      output P N Q d (z + (line a u, 0)) +
      (output P N Q d (z + (0, line b v)) - output P N Q d z) +
      (entries P N H a b *ᵥ u) ⬝ᵥ v := by
  rw [entries_eval]
  simp only [output, Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, add_zero,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  let x := act P z.1 j
  let y := act N z.2 j
  let r := act P (line a u) j
  let t := act N (line b v) j
  change Q j (x + r + (y + t) + d j) = Q j (x + r + y + d j) +
    (Q j (x + (y + t) + d j) - Q j (x + y + d j)) + H j r t
  rw [show x + r + (y + t) + d j = x + y + d j + r + t by abel,
    show x + r + y + d j = x + y + d j + r by abel,
    show x + (y + t) + d j = x + y + d j + t by abel]
  exact (h j).translate _ _ _

end Algebra

end
end PhasePrices.Mixed
