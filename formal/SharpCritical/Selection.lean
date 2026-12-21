import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive compact source piece on which image volume controls source mass.
The argument only requires reverse absolute continuity on the original piece. -/

noncomputable section

namespace SharpCritical

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {P : Measure X} [IsFiniteMeasure P] [P.InnerRegularCompactLTTop]
  {m : Measure Y} [IsFiniteMeasureOnCompacts m] {K : Set X} {F : X → Y}

/-- One-sided absolute continuity suffices. There is no assumption of a bounded
density for the original image, which may also have a singular component. -/
theorem positive_piece (hK : IsCompact K) (hF : Measurable F) (hc : ContinuousOn F K)
    (hac : m.restrict (F '' K) ≪ (P.restrict K).map F) (hpos : 0 < m (F '' K)) :
    ∃ S ⊆ K, IsCompact S ∧ 0 < P S ∧
      ∃ M : ℝ, 0 < M ∧ ∀ B ⊆ S, IsCompact B → P.real B ≤ M * m.real (F '' B) := by
  let ν := m.restrict (F '' K)
  let μ₀ := (P.restrict K).map F
  haveI : IsFiniteMeasure ν :=
    isFiniteMeasure_restrict.mpr (hK.image_of_continuousOn hc).measure_lt_top.ne
  have hns : ¬ ν ⟂ₘ μ₀ := by
    rintro ⟨E, _, hν, hμ⟩
    have hz : ν univ ≤ 0 := by
      calc
        ν univ = ν (E ∪ Eᶜ) := by rw [union_compl_self]
        _ ≤ ν E + ν Eᶜ := measure_union_le _ _
        _ = 0 := by rw [hν, show ν Eᶜ = 0 from hac hμ, add_zero]
    rw [show ν univ = m (F '' K) from Measure.restrict_apply_univ _] at hz
    exact hpos.not_ge hz
  obtain ⟨ε, hε, E, hE, hmass, hdom⟩ :=
    Measure.exists_positive_of_not_mutuallySingular ν μ₀ hns
  change 0 < (P.restrict K).map F E at hmass
  rw [Measure.map_apply hF hE, Measure.restrict_apply (hF hE)] at hmass
  obtain ⟨S, hS, hSc, hSP⟩ := ((hF hE).inter hK.measurableSet).exists_lt_isCompact_of_ne_top
    (measure_ne_top P _) hmass
  have he : 0 < (ε : ℝ) := NNReal.coe_pos.mpr hε
  refine ⟨S, hS.trans inter_subset_right, hSc, hSP, 1 / (ε : ℝ),
    one_div_pos.mpr he, ?_⟩
  intro B hBS hB
  have hBK : B ⊆ K := hBS.trans (hS.trans inter_subset_right)
  have himg := hB.image_of_continuousOn (hc.mono hBK)
  have hinc : B ⊆ F ⁻¹' ((F '' B) ∩ E) ∩ K := by
    intro x hx
    exact ⟨⟨mem_image_of_mem F hx, (hS (hBS hx)).1⟩, hBK hx⟩
  have hbound : (ε : ℝ≥0∞) * P B ≤ m (F '' B) := by
    calc
      _ ≤ (ε : ℝ≥0∞) * μ₀ ((F '' B) ∩ E) := by
        dsimp only [μ₀]
        rw [Measure.map_apply hF (himg.measurableSet.inter hE),
          Measure.restrict_apply (hF (himg.measurableSet.inter hE))]
        exact mul_le_mul_right (measure_mono hinc) _
      _ ≤ ν ((F '' B) ∩ E) := hdom _ himg.measurableSet
      _ ≤ m (F '' B) := (Measure.restrict_apply_le _ _).trans (measure_mono inter_subset_left)
  have hreal := ENNReal.toReal_mono himg.measure_lt_top.ne hbound
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hreal
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀' he]
  exact hreal

end SharpCritical
