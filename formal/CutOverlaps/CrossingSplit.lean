import CutOverlaps.CrossingScreen

/-! The suffix used at a deterministic cut is the true finite
affine translation of the rest of the spelling. The row identity
therefore has no endpoint approximation term. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (j : Fin m)

variable (i : ℕ)

def suffixLetters (x : Samples q) := MobiusOverlaps.Cuts.shift (i:ℤ) (Rectangle.value q j x)

def suffixPoint (x : Samples q) :=
  Affine.point (RatioMark.linear s) c (a.len j - i) (suffixLetters q j i x)

def prefixPoint (x : Samples q) := (a.productAt s c q j.val x).act
  (Affine.point (RatioMark.linear s) c i (Rectangle.value q j x))

theorem split_location (hi : i ≤ a.len j) (x : Samples q) :
    a.location s c q j x = a.prefixPoint s c q j i x +
      (a.afterLetters s c q j i x).act (a.suffixPoint s c q j i x) := by
  let w := Rectangle.value q j x
  let R := a.productAt s c q j.val x
  have e : Affine.point (RatioMark.linear s) c (a.len j) w =
      Affine.point (RatioMark.linear s) c i w +
      (multiply s i w).act (a.suffixPoint s c q j i x) := by
    conv_lhs => rw [←Nat.add_sub_of_le hi,Affine.split]
    rw [RatioMark.act_word]
    rfl
  change R.act (Affine.point (RatioMark.linear s) c (a.len j) w) = _
  rw [e,map_add]
  rfl

theorem prefixPoint_same {x y : Samples q}
    (h : y ∈ (rowPrefix q j i).atPoint x) :
    a.prefixPoint s c q j i y = a.prefixPoint s c q j i x := by
  have z : block 0 i (Rectangle.value q j y) = block 0 i (Rectangle.value q j x) := h.2
  rw [prefixPoint,prefixPoint,past_product j.isLt.le h.1]
  exact congrArg _ (congrFun (multiply_depends (Affine.letter (RatioMark.linear s) c) i z) 0)

theorem prefix_difference (hi : i ≤ a.len j) {x y z : Samples q}
    (hy : y ∈ (rowPrefix q j i).atPoint x) (hz : z ∈ (rowPrefix q j i).atPoint x) :
    a.location s c q j y - a.location s c q j z =
      (a.afterLetters s c q j i x).act (a.suffixPoint s c q j i y -
        a.suffixPoint s c q j i z) := by
  rw [a.split_location s c q j i hi,a.split_location s c q j i hi,
    a.prefixPoint_same s c q j i hy,a.prefixPoint_same s c q j i hz,
    prefix_level hy,prefix_level hz,map_sub,add_sub_add_left_eq_sub]

theorem suffixBound (norm : normalized s c) (x : Samples q) :
    ‖a.suffixPoint s c q j i x‖ ≤ 1 :=
  unit _ _ norm _ _

theorem prefix_diameter (norm : normalized s c) (hi : i ≤ a.len j)
    {x y : Samples q} (hy : y ∈ (rowPrefix q j i).atPoint x)
    {u : ℕ} (hit : u ≤ a.rowLevel s c q j i x) :
    (2:ℝ)^u * dist (a.location s c q j y) (a.location s c q j x) ≤ 4 := by
  let R := a.afterLetters s c q j i x
  have e := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) hit) R.pos.le).trans R.rounded.2
  have z := (norm_sub_le _ _).trans
    (add_le_add (a.suffixBound s c q j i norm y) (a.suffixBound s c q j i norm x))
  rw [dist_eq_norm,a.prefix_difference s c q j i hi hy ((rowPrefix q j i).mem x),
    scaled_difference,←mul_assoc]
  exact (mul_le_mul e z (norm_nonneg _) (by norm_num)).trans (by norm_num)

end CutOverlaps.Dictionary.Layout
