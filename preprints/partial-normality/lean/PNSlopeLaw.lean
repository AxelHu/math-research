import PNResample
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-! # The amplitude-weighted distribution of normalized slopes -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory

namespace LocalPhase
variable {b k : ℕ} (G : LocalPhase b k)

def slopeMap (z : ℝ × ℝ) : ℝ := Int.fract (G.slope (z.1+z.2))

def size (z : ℝ × ℝ) : ℝ := ‖G.A (z.1+z.2)‖

def weighted (μ : Measure (ℝ × ℝ)) :=
  μ.withDensity (fun z => ENNReal.ofReal (G.size z))

def law (μ : Measure (ℝ × ℝ)) : Measure ℝ := (G.weighted μ).map G.slopeMap

theorem size_cont : Continuous G.size :=
  G.Ac.norm.comp (continuous_fst.add continuous_snd)

theorem slope_meas : Measurable G.slopeMap :=
  (G.sc.comp (continuous_fst.add continuous_snd)).measurable.fract

variable (μ : Measure (ℝ × ℝ))

theorem size_int [IsFiniteMeasure μ] : Integrable G.size μ := by
  refine (integrable_const (1:ℝ)).mono' G.size_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun z => ?_))
  rw [size,norm_norm]
  exact G.unit _

theorem finite_law [IsFiniteMeasure μ] : IsFiniteMeasure (G.law μ) := by
  haveI : IsFiniteMeasure (G.weighted μ) :=
    isFiniteMeasure_withDensity_ofReal (G.size_int μ).hasFiniteIntegral
  unfold law
  infer_instance

theorem inside : ∀ᵐ s ∂(G.law μ), s ∈ Set.Icc (0:ℝ) 1 := by
  refine (ae_map_iff G.slope_meas.aemeasurable measurableSet_Icc).mpr ?_
  exact Filter.Eventually.of_forall (fun _ =>
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)

theorem integrate_law {a : ℝ} (D : Noise b) (eq : D.phi = major a) :
    (∫ s, D.test k s ∂(G.law μ)) = ∫ z, G.response D (z.1+z.2) ∂μ := by
  have hd : Measurable (fun z => ENNReal.ofReal (G.size z)) :=
    G.size_cont.measurable.ennreal_ofReal
  rw [law, integral_map G.slope_meas.aemeasurable (D.test_continuous k).aestronglyMeasurable,
    weighted, integral_withDensity_eq_integral_toReal_smul hd
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal (show 0 ≤ G.size z from norm_nonneg _),
    slopeMap, periodic_test D eq, smul_eq_mul]
  rfl

end LocalPhase

end Normality
