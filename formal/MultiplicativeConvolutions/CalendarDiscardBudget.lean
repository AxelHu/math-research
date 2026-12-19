import MultiplicativeConvolutions.AverageBadBand
import MultiplicativeConvolutions.OriginalCenterSurprisalMean
import Mathlib.Probability.Kernel.MeasurableLIntegral
/-! Transfer the true posterior discard expectation to an ordinary real-valued cost along the correlated original calendar path. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarDiscardBudget
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
def price (κ : Kernel Y Z) (G : Set (Y×Z)) (x : Y) := (κ x).real {z | (x,z)∉G}
theorem measurable_price (κ : Kernel Y Z) [IsFiniteKernel κ] {G : Set (Y×Z)} (hG : MeasurableSet G) :
    Measurable (price κ G) :=
  (Kernel.measurable_kernel_prodMk_left (κ:=κ) hG.compl).ennreal_toReal
theorem price_integrable (κ : Kernel Y Z) [IsMarkovKernel κ] {G : Set (Y×Z)} (hG : MeasurableSet G)
    (g : X→Y) (hg : Measurable g) (P : Measure X) [IsFiniteMeasure P] : Integrable (fun x=>price κ G (g x)) P := by
  apply Integrable.of_bound ((measurable_price κ hG).comp hg).aestronglyMeasurable 1
  apply Eventually.of_forall;intro x
  change ‖price κ G (g x)‖≤1
  rw [Real.norm_of_nonneg (show 0≤price κ G (g x) from ENNReal.toReal_nonneg)]
  exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
theorem price_integral (κ : Kernel Y Z) [IsMarkovKernel κ] (P : Measure X) [IsFiniteMeasure P] (g : X→Y)
    (hg : Measurable g) {G : Set (Y×Z)} (hG : MeasurableSet G) (Q : Measure Y) (hgQ : P.map g=Q) :
    (∫ x,price κ G (g x) ∂P)=(∫⁻ cal,κ cal {w | (cal,w)∉G} ∂Q).toReal := by
  rw [←hgQ]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun x=>show 0≤price κ G (g x) from ENNReal.toReal_nonneg))
    (((measurable_price κ hG).comp hg).aestronglyMeasurable),lintegral_map (f:=fun cal=>κ cal {w | (cal,w)∉G}) (Kernel.measurable_kernel_prodMk_left (κ:=κ) hG.compl) hg]
  congr 1
  apply lintegral_congr
  intro x
  exact ENNReal.ofReal_toReal (measure_ne_top _ _)
end MultiplicativeConvolutions.CalendarDiscardBudget
