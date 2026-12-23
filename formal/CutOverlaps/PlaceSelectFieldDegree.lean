import Mathlib.NumberTheory.FunctionField
import Mathlib.Data.Int.WithZero
import Mathlib.Algebra.Order.AbsoluteValue.Basic

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

open scoped NNReal
open FunctionField WithZero

def size (x : ℤᵐ⁰) : ℝ := WithZeroMulInt.toNNReal (show (2:ℝ≥0) ≠ 0 by norm_num) x

theorem size_mono : StrictMono size :=
  fun _ _ h => NNReal.coe_lt_coe.mpr
    (WithZeroMulInt.toNNReal_strictMono (show (1:ℝ≥0) < 2 by norm_num) h)

theorem size_degree (n : ℕ) : size (exp (n:ℤ)) = 2^n := by
  rw [size,WithZeroMulInt.toNNReal_neg_apply _ (by simp)]
  change ((↑((2:ℝ≥0) ^ (n:ℤ))):ℝ) = 2 ^ n
  simp

variable (K : Type) [Field K]

theorem size_ultra : IsNonarchimedean (fun x : RatFunc K => size (inftyValuation K x)) := by
  intro x y
  exact (size_mono.monotone ((inftyValuation K).map_add x y)).trans_eq
    size_mono.monotone.map_max

def degree : AbsoluteValue (RatFunc K) ℝ where
  toFun x := size (inftyValuation K x)
  map_mul' x y := by simp [size]
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by
    have z : size 0 = 0 := rfl
    rw [←z,size_mono.injective.eq_iff]
    exact not_iff_not.mp ((inftyValuation K).ne_zero_iff)
  add_le' x y := (size_ultra K x y).trans
    (max_le (le_add_of_nonneg_right (NNReal.coe_nonneg _))
      (le_add_of_nonneg_left (NNReal.coe_nonneg _)))

theorem degree_of_poly {p : Polynomial K} (h : p ≠ 0) :
    degree K (algebraMap (Polynomial K) (RatFunc K) p) = 2^p.natDegree := by
  change size (inftyValuationDef K _) = _
  rw [inftyValuation.polynomial _ h,size_degree]

end CutOverlaps.PlaceSelect.FieldTools
