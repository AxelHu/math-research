import CircleLists.Ordered.MeanColumn

/-! Square integrability of the unmasked rows suffices on an arbitrary angle measure. -/

noncomputable section
open Finset Matrix
open scoped Classical ComplexConjugate ComplexOrder MatrixOrder

namespace CircleLists.Ordered

open MeasureTheory

namespace Average

variable {Z W C Ω : Type*} [MeasurableSpace W] [MeasurableSpace Ω]
variable {ν : Measure W} {f : Z → W → ℂ} {L : Ω → List (Mask Z W C)}
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem conj_lp {g : W → ℂ} (hg : MemLp g 2 ν) :
    MemLp (fun w => conj (g w)) 2 ν :=
  hg.mono (Complex.continuous_conj.comp_aestronglyMeasurable hg.aestronglyMeasurable)
    (ae_of_all _ fun w => (RCLike.norm_conj (g w)).le)

theorem column_lp (h : Admissible L) (hf : ∀ z, MemLp (f z) 2 ν) (z : Z) :
    MemLp (fun w => column μ f L w z) 2 ν := by
  apply (hf z).mono
  · exact (hf z).aestronglyMeasurable.mul (h.symbol_measurable μ z).aestronglyMeasurable
  · exact ae_of_all _ fun w => by
      rw [column,norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (symbol_norm _ _ _ _)

theorem lower_entries (h : Admissible L) (hf : ∀ z, MemLp (f z) 2 ν) :
    finiteEntries ν (fun w => square (column μ f L w)) :=
  fun z y => (column_lp μ h hf z).integrable_mul (conj_lp (column_lp μ h hf y))

theorem upper_entries (h : Admissible L) (hf : ∀ z, MemLp (f z) 2 ν) :
    finiteEntries ν (pairColumn μ f L) :=
  fun z y => ((hf z).integrable_mul (conj_lp (hf y))).mul_bdd
    (h.pair_measurable μ z y).aestronglyMeasurable (ae_of_all _ (pair_norm μ L z y))

end Average

end CircleLists.Ordered
