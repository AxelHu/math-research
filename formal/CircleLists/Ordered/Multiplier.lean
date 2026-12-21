import CircleLists.Ordered.WeightRemainder

/-! Actual multiplication by a real bounded symbol on arbitrary vector-valued L² spaces. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Radial

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ν : Measure ℝ)

structure Factor where
  value : ℝ → ℝ
  measurable : Measurable value
  cap : ℝ
  nonneg : 0 ≤ cap
  bound : ∀ u, |value u| ≤ cap

variable (q : Factor)

theorem apply_mem (x : Lp E 2 ν) : MemLp (fun u => (q.value u : ℂ) • x u) 2 ν := by
  have hm : Measurable (fun u => (q.value u : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp q.measurable
  apply ((Lp.memLp x).const_smul (q.cap : ℂ)).mono
  · exact hm.aestronglyMeasurable.smul (Lp.aestronglyMeasurable x)
  refine ae_of_all _ (fun u => ?_)
  simp only [Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg q.nonneg]
  exact mul_le_mul_of_nonneg_right (q.bound u) (norm_nonneg _)

def applyFactor (x : Lp E 2 ν) : Lp E 2 ν := (apply_mem ν q x).toLp _

theorem apply_rep (x : Lp E 2 ν) :
    ∀ᵐ u ∂ν, applyFactor ν q x u = (q.value u : ℂ) • x u :=
  (apply_mem ν q x).coeFn_toLp

def linearFactor : Lp E 2 ν →ₗ[ℂ] Lp E 2 ν where
  toFun := applyFactor ν q
  map_add' x y := by
    apply Lp.ext
    filter_upwards [apply_rep ν q (x+y),apply_rep ν q x,apply_rep ν q y,
      Lp.coeFn_add x y,Lp.coeFn_add (applyFactor ν q x) (applyFactor ν q y)] with u he hx hy ha hb
    rw [he,hb,Pi.add_apply,hx,hy,ha,Pi.add_apply,smul_add]
  map_smul' c x := by
    change applyFactor ν q (c • x) = c • applyFactor ν q x
    apply Lp.ext
    filter_upwards [apply_rep ν q (c • x),apply_rep ν q x,Lp.coeFn_smul c x,
      Lp.coeFn_smul c (applyFactor ν q x)] with u he hx ha hb
    rw [he,hb,Pi.smul_apply,hx,ha,Pi.smul_apply,smul_comm]

theorem factor_bound (x : Lp E 2 ν) : ‖linearFactor ν q x‖ ≤ q.cap * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [apply_rep ν q x] with u hu
  change ‖applyFactor ν q x u‖ ≤ _
  rw [hu,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (q.bound u) (norm_nonneg _)

def mulOp : Lp E 2 ν →L[ℂ] Lp E 2 ν :=
  (linearFactor ν q).mkContinuous q.cap (factor_bound ν q)

theorem mul_rep (x : Lp E 2 ν) :
    ∀ᵐ u ∂ν, mulOp ν q x u = (q.value u : ℂ) • x u := apply_rep ν q x

theorem mul_norm : ‖mulOp (E:=E) ν q‖ ≤ q.cap :=
  ContinuousLinearMap.opNorm_le_bound _ q.nonneg (factor_bound ν q)

end Radial

end CircleLists.Ordered
