import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A distinguished direction and two quadratic forms

The Hermite number operator has lowest eigenvalue one. The argument only
needs the lower bound two on the orthogonal complement of this direction.
-/

noncomputable section
open scoped RealInnerProductSpace
open Real Filter Set

namespace EntropySecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The first mode and the gap to all higher modes. -/
structure Frame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  e : E
  unit : ‖e‖ = 1
  D : E →L[ℝ] E
  first : D e = e
  gap : ∀ z, 2 * ⟪z,z⟫ - ⟪e,z⟫ ^ 2 ≤ ⟪D z,z⟫

/-- A positive self-adjoint contraction. -/
structure Contraction (A : E →L[ℝ] E) : Prop where
  symm : ∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫
  square : ∀ z, ⟪A z,A z⟫ ≤ ⟪z,A z⟫

namespace Contraction

variable {A : E →L[ℝ] E} (h : Contraction A)
include h

theorem nonneg (z : E) : 0 ≤ ⟪z,A z⟫ :=
  real_inner_self_nonneg.trans (h.square z)

theorem upper (z : E) : ⟪z,A z⟫ ≤ ⟪z,z⟫ := by
  have hp := @real_inner_self_nonneg E _ _ (z - A z)
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h.symm] at hp
  linarith only [h.square z, hp]

theorem decreases (z : E) : ‖A z‖ ≤ ‖z‖ := by
  have H := (h.square z).trans (h.upper z)
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at H
  nlinarith only [H,norm_nonneg z]

end Contraction

namespace Frame

variable (P : Frame E)

theorem dot : ⟪P.e,P.e⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq,P.unit,one_pow]

theorem mode (v : E) : ⟪P.e,v⟫ ^ 2 ≤ ⟪v,v⟫ := by
  have h := norm_inner_le_norm (𝕜 := ℝ) P.e v
  rw [P.unit,one_mul,Real.norm_eq_abs] at h
  rw [real_inner_self_eq_norm_sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

theorem base (v : E) : ⟪v,v⟫ ≤ ⟪P.D v,v⟫ := by
  linarith only [P.mode v, P.gap v]

def speed (A : E →L[ℝ] E) (v : E) : E := P.D v + v - (2:ℝ) • A v

def x (A : E →L[ℝ] E) : ℝ := ⟪P.e,A P.e⟫

def f (A : E →L[ℝ] E) : ℝ := 1 - P.x A

def Q (A : E →L[ℝ] E) : ℝ := P.x A - ⟪A P.e,A P.e⟫

def loss (A : E →L[ℝ] E) (y : ℝ) : ℝ := min (2 * y - P.x A) (2 * P.f A / 3)

theorem Q_bounds {A : E →L[ℝ] E} (h : Contraction A) :
    0 ≤ P.Q A ∧ P.Q A ≤ P.x A * P.f A := by
  unfold Q f x
  constructor
  · exact sub_nonneg.mpr (h.square P.e)
  · linarith only [P.mode (A P.e)]

/-- Differential inequality in the order of quadratic forms. -/
def Riccati (A dA : E →L[ℝ] E) : Prop :=
  ∀ v, -2 * ⟪P.D v,A v⟫ + 2 * ⟪P.D (A v),A v⟫ ≤ ⟪v,dA v⟫

/-- The averaged splitting inequality. -/
def Average (A : E →L[ℝ] E) (y : ℝ) : Prop :=
  ∀ v, ⟪v,A v⟫ ≤ y * (⟪P.D v,v⟫ + ⟪v,v⟫)

theorem riccati_first {A dA : E →L[ℝ] E} (h : P.Riccati A dA) :
    P.x A * P.f A - 2 * P.Q A ≤ P.x dA / 2 := by
  have h0 := h P.e
  rw [P.first] at h0
  unfold f Q x
  linarith only [h0, P.gap (A P.e)]

end Frame

end EntropySecondOrder
