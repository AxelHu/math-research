import ConditionalPowers.ConditionalKernel
import Mathlib.MeasureTheory.SetAlgebra
import Mathlib.Tactic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped ENNReal MeasureTheory ProbabilityTheory
namespace ConditionalPowers.FibreRestriction
open ConditionalKernel

variable {Ω Y : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace Y]

/-- Conditioning commutes with restricting to an arbitrary measurable address
event, with precisely its true conditional mass as the normalization. This also
holds when that mass is zero. -/
theorem conditional_restrict (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω→Y) (hF : Measurable F)
    (S : Set Ω) (hS : MeasurableSet S) :
    ∀ᵐ y ∂μ.map F, (condDistrib id F μ y).restrict S =
      (condDistrib id F μ y S) • condDistrib id F (μ.restrict S) y := by
  let K := condDistrib id F μ
  let Q := condDistrib id F (μ.restrict S)
  let m := μ.map F
  have hs : Measurable (fun y => K y S) := Kernel.measurable_coe _ hS
  have ht (T : Set Ω) (hT : MeasurableSet T) :
      ∀ᵐ y ∂m, (K y).restrict S T = (K y S • Q y) T := by
    have hq := Kernel.measurable_coe Q hT
    have hk := Kernel.measurable_coe K (hT.inter hS)
    have h0 := map_restrict_eq_withDensity_condDistrib μ hF (hT.inter hS)
    have h1 := map_restrict_eq_withDensity_condDistrib (μ.restrict S) hF hT
    rw [Measure.restrict_restrict hT, h0,map_restrict_eq_withDensity_condDistrib μ hF hS] at h1
    have he : m.withDensity (fun y => K y (T∩S)) =
        m.withDensity ((fun y => K y S) * (fun y => Q y T)) := by
      rw [withDensity_mul m hs hq]
      exact h1
    have he' := (withDensity_eq_iff_of_sigmaFinite hk.aemeasurable (hs.mul hq).aemeasurable).mp he
    simpa only [Measure.restrict_apply hT,Measure.smul_apply,smul_eq_mul,Pi.mul_apply] using he'
  let C := generateSetAlgebra (countableGeneratingSet Ω)
  have hC : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have hgen : ‹MeasurableSpace Ω› = generateFrom C :=
    (generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet).symm
  have hcount : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hall : ∀ᵐ y ∂m, ∀ T∈C, (K y).restrict S T = (K y S • Q y) T :=
    (ae_ball_iff hcount).2 (fun T hT => ht T (hgen ▸ measurableSet_generateFrom hT))
  filter_upwards [hall] with y hy
  exact ext_of_generate_finite C hgen (fun _ ha _ hb _ => hC.inter_mem ha hb)
    hy (hy univ hC.univ_mem)

/-- A property of the restricted conditional law only needs to be transported
above values where that address event has positive conditional mass. -/
theorem of_positive_mass (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω→Y) (hF : Measurable F)
    {S : Set Ω} (hS : MeasurableSet S) {P : Y → Prop} (h : ∀ᵐ y ∂(μ.restrict S).map F,P y) :
    ∀ᵐ y ∂μ.map F, condDistrib id F μ y S ≠ 0 → P y := by
  rwa [map_restrict_eq_withDensity_condDistrib μ hF hS,ae_withDensity_iff (Kernel.measurable_coe _ hS)] at h

#print axioms conditional_restrict
end ConditionalPowers.FibreRestriction
