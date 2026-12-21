import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.MeasureTheory.Measure.Support

/-!
# Comparing the supports of the source posteriors

Joint laws have the observed variable first and the source variable second.
To compare conditional supports it suffices to test null rectangles with an
open second side. No domination of the full joint laws is required.
-/

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open scoped ENNReal

namespace CurvedFibres

variable {Y X : Type*} [MeasurableSpace Y] [TopologicalSpace X] [MeasurableSpace X]

/-- Null tests on all observations and open source windows. -/
def OpenTests (P Q : Measure (Y × X)) : Prop :=
  ∀ ⦃U : Set X⦄, IsOpen U → ∀ ⦃E : Set Y⦄, MeasurableSet E →
    Q (E ×ˢ U) = 0 → P (E ×ˢ U) = 0

variable {P Q : Measure (Y × X)}

theorem OpenTests.fst_ac (h : OpenTests P Q) : P.fst ≪ Q.fst := by
  refine Measure.AbsolutelyContinuous.mk ?_
  intro E hE hzero
  rw [Measure.fst_apply hE] at hzero ⊢
  have hprod : Prod.fst ⁻¹' E = E ×ˢ (Set.univ : Set X) := by
    ext a
    simp
  rw [hprod] at hzero ⊢
  exact h isOpen_univ hE hzero

variable [OpensMeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [IsFiniteMeasure P] [IsFiniteMeasure Q]

/-- Test on the output set on which the second conditional assigns zero mass. -/
theorem OpenTests.ae_zero (h : OpenTests P Q) {U : Set X} (hU : IsOpen U) :
    ∀ᵐ z ∂P.fst, Q.condKernel z U = 0 → P.condKernel z U = 0 := by
  let E := {z | Q.condKernel z U = 0}
  have hE : MeasurableSet E :=
    measurableSet_eq_fun (Q.condKernel.measurable_coe hU.measurableSet) measurable_const
  have hQ : Q (E ×ˢ U) = 0 := by
    rw [← Measure.setLIntegral_condKernel_eq_measure_prod hE hU.measurableSet,
      setLIntegral_eq_zero_iff hE (Q.condKernel.measurable_coe hU.measurableSet)]
    exact ae_of_all _ fun _ hz => hz
  have hP := h hU hE hQ
  rw [← Measure.setLIntegral_condKernel_eq_measure_prod hE hU.measurableSet,
    setLIntegral_eq_zero_iff hE (P.condKernel.measurable_coe hU.measurableSet)] at hP
  exact hP

variable [SecondCountableTopology X]

/-- All neighbourhoods can be tested on a single common set of output points. -/
theorem OpenTests.ae_support_subset (h : OpenTests P Q) :
    ∀ᵐ z ∂P.fst, (P.condKernel z).support ⊆ (Q.condKernel z).support := by
  have hbase : ∀ᵐ z ∂P.fst, ∀ U ∈ countableBasis X,
      Q.condKernel z U = 0 → P.condKernel z U = 0 :=
    (ae_ball_iff (countable_countableBasis X)).2 fun _ hU =>
      h.ae_zero (isOpen_of_mem_countableBasis hU)
  filter_upwards [hbase] with z hz
  intro x hx
  rw [Measure.mem_support_iff_forall] at hx ⊢
  intro V hV
  obtain ⟨U, hU, hxU, hUV⟩ := (isBasis_countableBasis X).mem_nhds_iff.mp hV
  have hpos : 0 < P.condKernel z U :=
    hx U ((isOpen_of_mem_countableBasis hU).mem_nhds hxU)
  have hne : Q.condKernel z U ≠ 0 := fun he => hpos.ne' (hz U hU he)
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) (measure_mono hUV)

/-- Section 6: mutual open tests identify the actual conditional supports. -/
theorem support_eq_of_openTests (h : OpenTests P Q) (h' : OpenTests Q P) :
    ∀ᵐ z ∂P.fst, (P.condKernel z).support = (Q.condKernel z).support := by
  filter_upwards [h.ae_support_subset, h.fst_ac.ae_le h'.ae_support_subset] with z h₁ h₂
  exact Subset.antisymm h₁ h₂

end CurvedFibres
