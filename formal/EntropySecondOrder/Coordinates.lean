import EntropySecondOrder.Path
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A positive number of modes and the number operator

Index i in Fin (d+1) stands for mode i+1. The constant coefficient will
be stored separately and does not enter this matrix.
-/

noncomputable section

open MeasureTheory Real Finset Filter
open scoped RealInnerProductSpace Topology

namespace EntropySecondOrder
namespace Modes

abbrev I (d : ℕ) := Fin (d+1)
abbrev V (d : ℕ) := EuclideanSpace ℝ (I d)

def degree {d : ℕ} (i : I d) : ℕ := i.val + 1

def axis {d : ℕ} (i : I d) : V d := PiLp.single 2 i 1

variable {d : ℕ}

@[simp] theorem degree_zero : degree (0 : I d) = 1 := rfl

theorem axis_apply (i j : I d) : axis i j = if j=i then 1 else 0 :=
  PiLp.single_apply 2 ℝ i 1 j

theorem dot (v w : V d) : ⟪v,w⟫ = ∑ i, v i * w i := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl (fun i _ => real_inner_comm _ _)

theorem axis_inner (i : I d) (v : V d) : ⟪axis i,v⟫ = v i := by
  simp [dot,axis_apply,ite_mul]

theorem sum_degree (f : ℕ → ℝ) :
    ∑ i : I d, f (degree i) = ∑ j ∈ range (d+1), f (j+1) :=
  Fin.sum_univ_eq_sum_range (fun j => f (j+1)) _

theorem sum_modes (d : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ range (d+2), f j = ∑ i : I d, f (degree i) + f 0 := by
  rw [sum_degree,sum_range_succ']

def unitMap (i j : I d) : V d →L[ℝ] V d :=
  (EuclideanSpace.proj j).smulRight (axis i)

def build (m : I d → I d → ℝ) : V d →L[ℝ] V d :=
  ∑ i, ∑ j, m i j • unitMap i j

theorem build_apply (m : I d → I d → ℝ) (v : V d) (i : I d) :
    build m v i = ∑ j, m i j * v j := by
  rw [← axis_inner,build]
  simp only [ContinuousLinearMap.sum_apply,inner_sum,ContinuousLinearMap.smul_apply,
    unitMap,ContinuousLinearMap.smulRight_apply,real_inner_smul_right,axis_inner,
    axis_apply,mul_ite,mul_zero,mul_one]
  simp

theorem build_deriv (m : ℝ → I d → I d → ℝ) (v : I d → I d → ℝ) (t : ℝ)
    (hm : ∀ i j, HasDerivAt (fun x => m x i j) (v i j) t) :
    HasDerivAt (fun x => build (m x)) (build v) t := by
  unfold build
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    (hm i j).smul_const (unitMap i j)

theorem build_cont (m : ℝ → I d → I d → ℝ)
    (hm : ∀ i j, Continuous (fun x => m x i j)) :
    Continuous (fun x => build (m x)) :=
  continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (hm i j).smul continuous_const

def number (d : ℕ) : V d →L[ℝ] V d :=
  build (fun i j => if i=j then (degree i:ℝ) else 0)

theorem number_apply (v : V d) (i : I d) : number d v i = degree i * v i := by
  simp [number,build_apply,ite_mul]

theorem number_gap (v : V d) :
    2 * ⟪v,v⟫ - ⟪axis 0,v⟫ ^ 2 ≤ ⟪number d v,v⟫ := by
  rw [axis_inner, dot, dot, mul_sum]
  have h : ∑ i : I d, (if i=0 then v i ^ 2 else 0) = v 0 ^ 2 := by simp
  rw [← h,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [number_apply]
  by_cases hi : i=0
  · rw [if_pos hi,hi,degree_zero,Nat.cast_one]
    exact le_of_eq (by ring)
  · have hn : 2 ≤ degree i := by
      unfold degree
      have hn : i.val ≠ 0 := fun hz => hi (Fin.ext hz)
      omega
    have hr : (2:ℝ) ≤ degree i := by exact_mod_cast hn
    rw [if_neg hi,sub_zero,mul_assoc (degree i:ℝ)]
    exact mul_le_mul_of_nonneg_right hr (mul_self_nonneg _)

def frame (d : ℕ) : Frame (V d) where
  e := axis 0
  unit := by rw [axis,PiLp.norm_single,norm_one]
  D := number d
  first := by
    apply PiLp.ext
    intro i
    rw [number_apply,axis_apply]
    split
    · subst i
      simp
    · exact mul_zero _
  gap := number_gap

theorem frame_x (A : V d →L[ℝ] V d) : (frame d).x A = A (axis 0) 0 :=
  axis_inner _ _

end Modes
end EntropySecondOrder
