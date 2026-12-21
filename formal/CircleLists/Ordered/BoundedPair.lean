import CircleLists.Ordered.Envelope

/-! Both integrated kernels are measurable and dominated prior to testing against any pin vector. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W C Ω : Type*}
variable [MeasurableSpace Z] [MeasurableSpace W] [MeasurableSpace Ω]
variable {ν : Measure W} {f : Z → W → ℂ} {D : Ω → List (Mask Z W C)} {g : W → ℝ}

variable [SFinite ν] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem actual_bounded (h : Joint D) (hf : Majorized ν f g) :
    Bounded (actual μ ν f D) (∫ w, ‖g w‖^2 ∂ν) := by
  let a := fun p : Z × W => column μ f D p.2 p.1
  have hm : Measurable a := h.column μ hf
  refine integrate_bounded hf.envelope _ (joint_pair hm) ?_
  intro z y w
  change ‖column μ f D w z * conj (column μ f D w y)‖ ≤ ‖g w‖^2
  rw [norm_mul,RCLike.norm_conj,sq]
  exact mul_le_mul (column_norm μ hf z w) (column_norm μ hf y w)
    (norm_nonneg _) (norm_nonneg _)

theorem upper_bounded (h : Joint D) (hf : Majorized ν f g) :
    Bounded (upper μ ν f D) (∫ w, ‖g w‖^2 ∂ν) := by
  have hm := (joint_pair hf.joint).mul (h.pairSymbol μ)
  refine integrate_bounded hf.envelope _ hm ?_
  intro z y w
  change ‖f z w * conj (f y w) * pairSymbol μ D z y w‖ ≤ ‖g w‖^2
  rw [norm_mul,sq]
  apply (mul_le_of_le_one_right (norm_nonneg _) (pair_norm μ D z y w)).trans
  rw [norm_mul,RCLike.norm_conj]
  exact mul_le_mul (hf.bound z w) (hf.bound y w) (norm_nonneg _) (norm_nonneg _)

end Average

end CircleLists.Ordered
