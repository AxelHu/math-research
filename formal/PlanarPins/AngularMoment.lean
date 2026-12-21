import PlanarPins.AngularPairs

/-! Expanding the pin integral into all pairs before choosing any exceptional lists. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


structure Cloud (X : Type*) [Fintype X] where
  mass : X → ℝ
  pos : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x ≤ 1

namespace AngularField

variable {X I F : Type*} [Fintype X] [Fintype I] [MeasurableSpace F]
    {ν : Measure F} {H : ℝ} (T : AngularField X I ν H) (μ : Cloud X)

def score (p : F) (i : I) := ∑ x, μ.mass x*T.q x i p
def square (p : F) := ∑ i, T.score μ p i ^ 2

theorem positive (p : F) (i : I) : 0 ≤ T.score μ p i :=
  sum_nonneg fun x _ => mul_nonneg (μ.pos x) (T.nonneg x i p)

theorem line (p : F) : ∑ i, T.score μ p i ≤ H := by
  unfold score
  rw [sum_comm]
  simp only [←mul_sum]
  calc
    _ ≤ ∑ x, μ.mass x*H := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (T.total x p) (μ.pos _)
    _ ≤ H := by rw [←Finset.sum_mul]; exact mul_le_of_le_one_left T.pos μ.total

theorem expand (p : F) :
    T.square μ p = ∑ x, ∑ y, μ.mass x * μ.mass y * T.cross x y p := by
  have he (i : I) : T.score μ p i ^ 2 =
      ∑ x, ∑ y, μ.mass x * μ.mass y * (T.q x i p * T.q y i p) := by
    rw [score,sq,Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [square,he]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [cross,mul_sum]

variable [IsFiniteMeasure ν]

theorem square_integrable : Integrable (T.square μ) ν := by
  rw [show T.square μ = _ from funext (T.expand μ)]
  exact integrable_finset_sum univ fun x _ => integrable_finset_sum univ fun y _ =>
    (T.cross_integrable x y).const_mul _

theorem second :
    (∫ p, T.square μ p ∂ν) = ∑ x, ∑ y, μ.mass x * μ.mass y * ∫ p, T.cross x y p ∂ν := by
  have hi (x y : X) : Integrable (fun p => μ.mass x * μ.mass y * T.cross x y p) ν :=
    (T.cross_integrable x y).const_mul _
  simp_rw [T.expand μ]
  rw [integral_finset_sum _ (fun x _ => integrable_finset_sum _ (fun y _ => hi x y))]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finset_sum _ (fun y _ => hi x y)]
  exact sum_congr rfl fun y _ => integral_const_mul _ _

end AngularField

end PlanarPins
