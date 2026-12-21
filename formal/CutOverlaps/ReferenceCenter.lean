import CutOverlaps.PredictableProduct

noncomputable section

/-! Convex combinations in a cell. Work with a law
on indices so that several atoms can have one value. -/

open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Cell

variable {E L : Type*} (p : Law E) (f : E → L)

def fraction (z : E) (j : Fin p.size) := part p f z j / size p f z

theorem fractions (i : Fin p.size) :
    ∑ j, fraction p f (p.value i) j = 1 := by
  unfold fraction
  rw [←sum_div]
  exact div_self (positive p f i).ne'

theorem nonnegative (i j : Fin p.size) : 0 ≤ fraction p f (p.value i) j :=
  div_nonneg (nn p f _ j) (positive p f i).le

theorem weights (z : E) (u : E → ℝ) :
    average p f u z = ∑ j, fraction p f z j*u (p.value j) := by
  rw [average,sum_div]
  exact sum_congr rfl fun _ _ => (div_mul_eq_mul_div ..).symm

theorem square (i : Fin p.size) (u : E → ℝ) :
    average p f u (p.value i)^2 ≤ average p f (fun y => u y ^ 2) (p.value i) := by
  let c := average p f u (p.value i)
  have h := compare p f i (fun y => (2*c)*u y)
    (fun y => u y ^ 2 + c^2) fun j _ => by nlinarith only [sq_nonneg (u (p.value j)-c)]
  rw [Transfer.average_mul,add,constant] at h
  unfold c at h
  linarith only [h]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (Y : E → V)

def center (z : E) : V := ∑ j, fraction p f z j • Y (p.value j)

theorem fixed_center {x y : E} (h : f x = f y) :
    center p f Y x = center p f Y y := by
  unfold center fraction size
  rw [same p f h]

def read (l : L) : V :=
  if h : ∃ z, f z = l then center p f Y h.choose else 0

theorem reading (z : E) : read p f Y (f z) = center p f Y z := by
  have e : ∃ y, f y = f z := ⟨z,rfl⟩
  rw [read,dif_pos e]
  exact fixed_center p f Y e.choose_spec

theorem distance (z : V) (i : Fin p.size) :
    dist z (center p f Y (p.value i)) ≤ average p f (fun y => dist z (Y y)) (p.value i) := by
  have eq : z - center p f Y (p.value i) =
      ∑ j, fraction p f (p.value i) j • (z-Y (p.value j)) := by
    simp_rw [smul_sub]
    rw [sum_sub_distrib,←Finset.sum_smul,fractions,one_smul]
    rfl
  rw [dist_eq_norm,eq,weights]
  refine (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (nonnegative p f i j),dist_eq_norm]

theorem distance_square (z : V) (i : Fin p.size) :
    dist z (center p f Y (p.value i)) ^ 2 ≤
      average p f (fun y => dist z (Y y) ^ 2) (p.value i) :=
  (pow_le_pow_left₀ dist_nonneg (distance p f Y z i) _).trans
    (square p f i fun y => dist z (Y y))

end CutOverlaps.Dictionary.Cell

/-! A conditional form of the finite tower property.
The identity is pointwise at the label of every
conditioning value. -/

open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Cell

variable {E L J : Type*} (p : Law E) (f : E → L) (g : E → J) (u : E → ℝ)
    (finer : ∀ x y, g x = g y → f x = f y)
include finer

theorem restriction (i : Fin p.size) (z : E) :
    p.weight i * average p g (fun y => if f y = f z then u y else 0) (p.value i) =
      part p f z i * average p g u (p.value i) := by
  by_cases h : f (p.value i) = f z
  · rw [part,if_pos h]
    congr 1
    apply le_antisymm
    · exact compare p g i _ _ fun j hj => by rw [if_pos ((finer _ _ hj).trans h)]
    exact compare p g i _ _ fun j hj => by rw [if_pos ((finer _ _ hj).trans h)]
  have e : average p g (fun y => if f y = f z then u y else 0) (p.value i) =
      average p g (fun _ => 0) (p.value i) := by
    apply le_antisymm
    · exact compare p g i _ _ fun j hj => by rw [if_neg (mt (finer _ _ hj).symm.trans h)]
    exact compare p g i _ _ fun j hj => by rw [if_neg (mt (finer _ _ hj).symm.trans h)]
  rw [e,constant,mul_zero,part,if_neg h,zero_mul]

theorem condition (z : E) : average p f (average p g u) z = average p f u z := by
  have h := tower p g (fun y => if f y = f z then u y else 0)
  simp_rw [restriction p f g u finer] at h
  rw [average,average,h]
  refine congrArg (· / size p f z) (sum_congr rfl fun i _ => ?_)
  by_cases eq : f (p.value i) = f z <;> simp [part,eq]

end CutOverlaps.Dictionary.Cell
