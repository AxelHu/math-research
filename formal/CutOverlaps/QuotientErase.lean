import CutOverlaps.QuotientRecover

/-! A direction parallel to a moving basis vector disappears
from the transverse reading and all remaining rows. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Finset
variable {K I : Type*} [Fintype K] [Fintype I] {V : Plane K}
    {v w : I → Space K} {δ : ℝ}

variable {A : Type*} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable (R : DualRows V v) (U : Change V v w δ)


theorem distance_without {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Space K →L[ℝ] E) {u : Space K} (zero : f u = 0) (x y : Space K) :
    dist (f x) (f y) ≤ ‖f‖ * dist (project u x) (project u y) := by
  have e (z) : f (project u z) = f z := by
    rw [project,map_sub,map_smul,zero,smul_zero,sub_zero]
  rw [dist_eq_norm,dist_eq_norm,←e x,←e y,←map_sub]
  exact f.le_opNorm _

include R in
theorem cross_axis (i : I) : cross U (w i) = 0 := by
  rw [cross,ContinuousLinearMap.comp_apply,U.axis]
  exact kills V (R.within i)

omit [Fintype I] in
theorem cross_size : ‖cross U‖ ≤ 2 := by
  refine ((perpendicular V).opNorm_comp_le U.back).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) (projection_size _)).trans U.small

theorem dual_size (i : I) : ‖(R.coord i).comp U.back‖ ≤ R.weight * 2 :=
  ((R.coord i).opNorm_comp_le U.back).trans
    (mul_le_mul (R.coord_le _) U.small (norm_nonneg _) R.weight_nn)

theorem dual_axis {i j : I} (ne : j ≠ i) : (R.coord j).comp U.back (w i) = 0 := by
  rw [ContinuousLinearMap.comp_apply,U.axis,R.dual,if_neg ne.symm]

def labels (k : ℕ) (M : ℝ) (x : Path A) :=
  ((transverse r norm (cross U)).tag k M x,(dualRead r norm R U).tag k M x)

theorem deleting {k : ℕ} {M C : ℝ} (mp : 0 < M)
    (big : 2*C ≤ M) (weight : R.weight*2*C ≤ M) (i : I) {x y : Path A}
    (col : labels r norm R U k M x = labels r norm R U k M y)
    (close : dist (sight r norm (w i) y) (sight r norm (w i) x) ≤ C*period k) :
    y ∈ ((dualRead r norm R U).omitCoord
      ((transverse r norm (cross U)).cells k M univ) M k i).atPoint x := by
  constructor
  · apply (transverse r norm (cross U)).packed mp (congrArg Prod.fst col)
    intro j _
    have h := PiLp.dist_apply_le (shadow r norm (cross U) y) (shadow r norm (cross U) x) j
    rw [Real.dist_eq] at h
    refine h.trans ((distance_without _ (cross_axis R U i) _ _).trans ?_)
    refine (mul_le_mul (cross_size U) close dist_nonneg (by norm_num)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right big (period_pos _).le
  apply (dualRead r norm R U).packed mp (congrArg Prod.snd col)
  intro j hj
  have e := distance_without _ (dual_axis R U (mem_erase.mp hj).1)
    (Natural.code r norm y) (Natural.code r norm x)
  rw [Real.dist_eq] at e
  refine e.trans ((mul_le_mul (dual_size R U _) close dist_nonneg
    (mul_nonneg R.weight_nn (by norm_num))).trans ?_)
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right weight (period_pos _).le

end CutOverlaps.Dictionary.Past.Quotient
