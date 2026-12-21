import CircleLists.Ordered.AtAngle
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-! Arbitrary translation probabilities with jointly measurable factor products. No bound on the number of cells is needed. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W C Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure W}

structure Admissible (L : Ω → List (Mask Z W C)) : Prop where
  nestedLists : ∀ ω, nested (L ω)
  factors : ∀ z, Measurable (fun p : W × Ω => full (L p.2) z p.1)
  pairs : ∀ z y, Measurable (fun p : W × Ω => surviving (L p.2) z y p.1)

def symbol (μ : Measure Ω) (L : Ω → List (Mask Z W C)) (z : Z) (w : W) :=
  ∫ ω, full (L ω) z w ∂μ

def pairSymbol (μ : Measure Ω) (L : Ω → List (Mask Z W C)) (z y : Z) (w : W) :=
  ∫ ω, surviving (L ω) z y w ∂μ

omit [MeasurableSpace W] in
theorem symbol_norm (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → List (Mask Z W C)) (z : Z) (w : W) : ‖symbol μ L z w‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun ω => full (L ω) z w)
    (ae_of_all _ fun ω => full_norm (L ω) z w)
  simpa only [probReal_univ,one_mul] using h

omit [MeasurableSpace W] in
theorem pair_norm (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : Ω → List (Mask Z W C)) (z y : Z) (w : W) : ‖pairSymbol μ L z y w‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun ω => surviving (L ω) z y w)
    (ae_of_all _ fun ω => surviving_norm (L ω) z y w)
  simpa only [probReal_univ,one_mul] using h

namespace Admissible

variable {L : Ω → List (Mask Z W C)} (h : Admissible L)
include h

theorem factor_int (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Z) (w : W) :
    Integrable (fun ω => full (L ω) z w) μ := by
  have hm : Measurable (fun ω => full (L ω) z w) :=
    (h.factors z).comp (measurable_const.prodMk measurable_id)
  exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun ω => full_norm (L ω) z w))

theorem pair_int (μ : Measure Ω) [IsProbabilityMeasure μ] (z y : Z) (w : W) :
    Integrable (fun ω => surviving (L ω) z y w) μ := by
  have hm : Measurable (fun ω => surviving (L ω) z y w) :=
    (h.pairs z y).comp (measurable_const.prodMk measurable_id)
  exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ (fun ω => surviving_norm (L ω) z y w))

theorem symbol_measurable (μ : Measure Ω) [IsProbabilityMeasure μ] (z : Z) :
    StronglyMeasurable (symbol μ L z) :=
  (h.factors z).stronglyMeasurable.integral_prod_right'

theorem pair_measurable (μ : Measure Ω) [IsProbabilityMeasure μ] (z y : Z) :
    StronglyMeasurable (pairSymbol μ L z y) :=
  (h.pairs z y).stronglyMeasurable.integral_prod_right'

end Admissible

end Average

end CircleLists.Ordered
