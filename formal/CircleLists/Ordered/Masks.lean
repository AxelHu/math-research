import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-! Finite angular masks. The pin labels need not belong to a finite ambient grid. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

/-- A common input multiplier on each cell. Complex contractions are allowed. -/
structure Mask (Z W C : Type*) where
  cell : Z → C
  val : C → W → ℂ
  contract : ∀ c w, ‖val c w‖ ≤ 1

variable {Z W C : Type*} [Fintype Z] [Fintype W]

def gram (T : Matrix Z W ℂ) := T * Tᴴ

omit [Fintype Z] in
theorem gram_apply (T : Matrix Z W ℂ) (z y : Z) :
    gram T z y = ∑ w, T z w * conj (T y w) := by
  simp [gram,Matrix.mul_apply]

theorem gram_psd (T : Matrix Z W ℂ) : (gram T).PosSemidef :=
  posSemidef_self_mul_conjTranspose T

namespace Mask

variable (P Q : Mask Z W C)

def precedes := ∀ ⦃z y⦄, P.cell z ≠ P.cell y → Q.cell z ≠ Q.cell y

def atPin (z : Z) (w : W) := P.val (P.cell z) w

def act (T : Matrix Z W ℂ) := Matrix.of fun z w => P.atPin z w * T z w

omit [Fintype Z] [Fintype W] in
theorem act_apply (T : Matrix Z W ℂ) (z : Z) (w : W) :
    P.act T z w = P.atPin z w * T z w := rfl

def cost (c : C) (w : W) := 1 - Complex.normSq (P.val c w)

omit [Fintype Z] [Fintype W] in
theorem cost_nn (c : C) (w : W) : 0 ≤ P.cost c w := by
  rw [cost,Complex.normSq_eq_norm_sq]
  have h := P.contract c w
  nlinarith only [h,norm_nonneg (P.val c w)]

def fragment (T : Matrix Z W ℂ) (c : C) (w : W) (z : Z) :=
  if P.cell z = c then T z w else 0

def cellLoss (T : Matrix Z W ℂ) (c : C) :=
  ∑ w, (P.cost c w:ℂ) • vecMulVec (P.fragment T c w) (star (P.fragment T c w))

def correction (T : Matrix Z W ℂ) :=
  ∑ c ∈ univ.image P.cell, P.cellLoss T c

theorem correction_psd (T : Matrix Z W ℂ) : (P.correction T).PosSemidef := by
  apply posSemidef_sum
  intro c _
  apply posSemidef_sum
  intro w _
  exact (posSemidef_vecMulVec_self_star _).smul (Complex.zero_le_real.mpr (P.cost_nn c w))

end Mask

end CircleLists.Ordered
