import CircleLists.Ordered.BoundedPair

/-! Absolute integrability of the pin-pair and angle product required by the TT* identity. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
variable {ρ : Measure Z} {ν : Measure W} {u : Z → W → ℂ} {g : W → ℝ} {x : Z → ℂ}

def tested (u : Z → W → ℂ) (x : Z → ℂ) (p : Z × Z) (w : W) :=
  (conj (x p.1) * x p.2) * (u p.1 w * conj (u p.2 w))

theorem tested_int (hu : Majorized ν u g) (hx : Integrable x ρ) :
    Integrable (Function.uncurry (tested u x)) ((ρ.prod ρ).prod ν) := by
  let a (p : Z × Z) := conj (x p.1) * x p.2
  have ha : Integrable a (ρ.prod ρ) := (conj_int hx).mul_prod hx
  have hb : Integrable (fun w => ‖g w‖^2) ν := by
    simpa only [sq,Pi.mul_def] using hu.envelope.norm.integrable_mul hu.envelope.norm
  apply (ha.norm.mul_prod hb).mono'
  · have hm : AEStronglyMeasurable (fun t : (Z × Z) × W => a t.1) ((ρ.prod ρ).prod ν) :=
      ha.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    exact hm.mul (joint_pair hu.joint).aestronglyMeasurable
  · refine ae_of_all _ (fun t => ?_)
    change ‖a t.1 * (u t.1.1 t.2 * conj (u t.1.2 t.2))‖ ≤ ‖a t.1‖ * ‖g t.2‖^2
    rw [norm_mul,norm_mul (u t.1.1 t.2),RCLike.norm_conj (u t.1.2 t.2),sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hu.bound _ _) (hu.bound _ _) (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)

def adjoint (ρ : Measure Z) (u : Z → W → ℂ) (x : Z → ℂ) (w : W) :=
  ∫ z, conj (u z w) * x z ∂ρ

omit [MeasurableSpace W] in
theorem tested_product [SFinite ρ] (u : Z → W → ℂ) (x : Z → ℂ) (w : W) :
    (∫ p, tested u x p w ∂(ρ.prod ρ)) = ((‖adjoint ρ u x w‖^2 : ℝ) : ℂ) := by
  let b (z : Z) := conj (u z w) * x z
  have ht (p : Z × Z) : tested u x p w = conj (b p.1) * b p.2 := by
    simp only [tested,b,map_mul,starRingEnd_self_apply]
    ring
  simp_rw [ht]
  erw [integral_prod_mul (fun z => conj (b z)) b,integral_conj,Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self]
  rfl

end Average

end CircleLists.Ordered
