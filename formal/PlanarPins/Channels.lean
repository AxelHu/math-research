import PlanarPins.Critical
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Positive angular channels and the bilinear bound after summing the two different table indices. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


/-- A horizontal sum over arcs and a vertical sum over frequencies.
The vertical bound already includes the aperture, denoted by a. -/
structure Channels (X I J : Type*) [Fintype I] [Fintype J] (a A B : ℝ) where
  P : X → I → J → ℝ
  nonneg : ∀ x i j, 0 ≤ P x i j
  row : ∀ x i, ∑ j, P x i j ≤ A
  column : ∀ x j, ∑ i, P x i j ≤ B*a
  posA : 0 ≤ A
  posB : 0 ≤ B

namespace Channels

variable {X I J : Type*} [Fintype I] [Fintype J] {a A B : ℝ}
    (C : Channels X I J a A B)

def shell (x y : X) (δ : ℝ) (s : Finset J) :=
  (∑ i, (∑ j, C.P x i j) * ∑ j ∈ s, C.P y i j) / δ

theorem shell_bound (x y : X) {δ d : ℝ} (hδ : 0 < δ) (s : Finset J)
    (width : s.card*a ≤ δ*d) : C.shell x y δ s ≤ A*B*d := by
  apply (div_le_iff₀ hδ).2
  have h₁ : (∑ i, (∑ j, C.P x i j) * ∑ j ∈ s, C.P y i j) ≤
      A * ∑ j ∈ s, ∑ i, C.P y i j := by
    rw [sum_comm (s:=s),mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (C.row x i)
      (sum_nonneg fun j _ => C.nonneg y i j)
  have h₂ := sum_le_sum (s:=s) (fun j _ => C.column y j)
  rw [sum_const,nsmul_eq_mul] at h₂
  exact h₁.trans ((mul_le_mul_of_nonneg_left h₂ C.posA).trans
    (by linarith only [mul_le_mul_of_nonneg_left width (mul_nonneg C.posA C.posB)]))

end Channels

/-- Integrate over a pin domain with an arbitrary probability law.
A bounded domain with Lebesgue measure can be normalized once. -/
structure AngularField (X I : Type*) [Fintype I] {F : Type*} [MeasurableSpace F]
    (ν : Measure F) (B : ℝ) where
  q : X → I → F → ℝ
  nonneg : ∀ x i p, 0 ≤ q x i p
  measurable : ∀ x i, AEStronglyMeasurable (q x i) ν
  total : ∀ x p, ∑ i, q x i p ≤ B
  pos : 0 ≤ B

namespace AngularField

variable {X I F : Type*} [Fintype I] [MeasurableSpace F]
    {ν : Measure F} {B : ℝ} (T : AngularField X I ν B)

def cross (x y : X) (p : F) := ∑ i, T.q x i p*T.q y i p

theorem bound (x : X) (i : I) (p : F) : T.q x i p ≤ B :=
  (single_le_sum (s:=univ) (f:=fun j => T.q x j p)
    (fun j _ => T.nonneg x j p) (mem_univ i)).trans (T.total x p)

theorem cross_nn (x y : X) (p : F) : 0 ≤ T.cross x y p :=
  sum_nonneg fun i _ => mul_nonneg (T.nonneg x i p) (T.nonneg y i p)

theorem cross_bound (x y : X) (p : F) : T.cross x y p ≤ B^2 := by
  rw [sq]
  have h := sum_le_sum (s:=univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (T.bound y i p) (T.nonneg x i p))
  rw [←sum_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (T.total x p) T.pos)

theorem cross_integrable [IsFiniteMeasure ν] (x y : X) : Integrable (T.cross x y) ν := by
  refine Integrable.of_bound ?_ (B^2) ?_
  · exact Finset.aestronglyMeasurable_fun_sum univ fun i _ =>
      (T.measurable x i).mul (T.measurable y i)
  · exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (T.cross_nn x y p)]
      exact T.cross_bound x y p

end AngularField

end PlanarPins
