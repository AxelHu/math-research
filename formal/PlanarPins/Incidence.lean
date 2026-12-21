import PlanarPins.AngularMoment

/-! Incidence on an arbitrary pin probability space, including coincident cells. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


variable {X I J F : Type*} [Fintype X] [Fintype I] [Fintype J] [MeasurableSpace F]
  {ν : Measure F} {a A B H n M E : ℝ}

/-- d is a reciprocal distance majorant. Its diagonal may be set to zero.
The initial powers of R are left free in this interface. -/
structure Incidence (T : AngularField X I ν H) (μ : Cloud X)
    (C : Channels X I J a A B) (n M E : ℝ) where
  d : X → X → ℝ
  positive : ∀ x y, 0 ≤ d x y
  atom : ∀ x, μ.mass x ≤ M
  atom_nonneg : 0 ≤ M
  energy : ∑ x, ∑ y, μ.mass x*μ.mass y*d x y ≤ E
  mesh : 0 ≤ a
  length : 0 ≤ n
  split : ∀ x y, x ≠ y → Split T C x y (d x y) n

namespace Incidence

variable {T : AngularField X I ν H} {μ : Cloud X} {C : Channels X I J a A B}
    (D : Incidence T μ C n M E)

include D

theorem coeff : 0 ≤ a*H^2+n*(A*B) :=
  add_nonneg (mul_nonneg D.mesh (sq_nonneg H)) (mul_nonneg D.length (mul_nonneg C.posA C.posB))

theorem pointwise [IsProbabilityMeasure ν] (x y : X) :
    μ.mass x*μ.mass y*(∫ p, T.cross x y p ∂ν) ≤
      (if y = x then μ.mass x*(M*H^2) else 0) +
      (a*H^2+n*(A*B))*(μ.mass x*μ.mass y*D.d x y) := by
  by_cases hy : y = x
  · subst y
    rw [if_pos rfl]
    apply le_add_of_le_of_nonneg _
      (mul_nonneg D.coeff (mul_nonneg (mul_nonneg (μ.pos x) (μ.pos x)) (D.positive x x)))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (D.atom x) (T.diagonal x) (integral_nonneg (T.cross_nn x x))
        D.atom_nonneg) (μ.pos x)
  · rw [if_neg hy,zero_add,mul_left_comm (a*H^2+n*(A*B))]
    exact mul_le_mul_of_nonneg_left (T.pair C (D.positive x y) (D.split x y (Ne.symm hy)))
      (mul_nonneg (μ.pos x) (μ.pos y))

theorem bound [IsProbabilityMeasure ν] :
    (∫ p, T.square μ p ∂ν) ≤ M*H^2 + (a*H^2+n*(A*B))*E := by
  rw [T.second μ]
  apply (sum_le_sum (fun x _ => sum_le_sum (fun y _ => D.pointwise x y))).trans
  simp only [sum_add_distrib,Finset.sum_ite_eq',mem_univ,if_true,←mul_sum]
  apply add_le_add _ (mul_le_mul_of_nonneg_left D.energy D.coeff)
  rw [←Finset.sum_mul]
  exact mul_le_of_le_one_left (mul_nonneg D.atom_nonneg (sq_nonneg _)) μ.total

end Incidence

end PlanarPins
