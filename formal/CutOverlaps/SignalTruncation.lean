import CutOverlaps.SignalOrdinary

/-! Uniformly absolutely continuous changes of law preserve
a sublinear observation price. We keep the finite-measure
calculation on the actual partitions. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Signal
open Cells

variable {Ω J : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X O R : Cells Ω} {V : Set Ω} {D η : ℝ} {m : ℕ}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem cmi_mixture (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X O R : Cells Ω) :
    cmi (P+Q) X O R ≤ cmi P X O R + cmi Q X O R + (P+Q).real univ / Real.log 2 := by
  unfold cmi
  linarith only [entropy_upper P Q X R,entropy_lower P Q X (R.pair O)]

theorem truncate (ac : ν ≪ μ) (nn : 0 ≤ D)
    (small : ν.real (high μ ν D) ≤ η) (pm : 0 < m) (full : Lists X R m)
    (O : Cells Ω) :
    cmi ν X O R ≤ D*(cmi μ X O R + 1/Real.log 2) +
      η*bits (1/m) + 1/Real.log 2 := by
  let E := high μ ν D
  have meas : MeasurableSet E := high_measurable _ _ _
  have dom : Dominates μ (ν.restrict Eᶜ) D := by
    intro B mB
    have price := localized ac nn (mB.inter meas.compl) (inter_subset_right :
      B ∩ Eᶜ ⊆ Eᶜ)
    rw [show high μ ν D = E from rfl,inter_compl_self,measureReal_empty,add_zero] at price
    rw [measureReal_def,Measure.restrict_apply mB]
    exact price.trans (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left) nn)
  have rare := (cmi_le_entropy (ν.restrict E) X O R).trans
    (full.price _ pm MeasurableSet.univ)
  have mass : (ν.restrict E).real univ = ν.real E := by
    rw [measureReal_def,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    rfl
  rw [mass] at rare
  have upper := cmi_mixture (ν.restrict E) (ν.restrict Eᶜ) X O R
  rw [Measure.restrict_add_restrict_compl meas,probReal_univ,add_comm (cmi _ _ _ _)] at upper
  exact upper.trans (add_le_add (add_le_add (cmi_comparison nn dom X O R)
    (rare.trans (mul_le_mul_of_nonneg_right small (Grid.list_price_nonneg pm)))) le_rfl)

variable {Q : J → Measure Ω} [∀ j, IsProbabilityMeasure (Q j)]

theorem cutoff (ac : FamilyAC μ Q) (pos : 0 < η) :
    ∃ D : ℝ, 0 < D ∧ ∀ j, (Q j).real (high μ (Q j) D) ≤ η := by
  obtain ⟨δ,live,small⟩ := ac η pos
  refine ⟨1/δ,by positivity,fun j => small j _ (high_measurable _ _ _) ?_⟩
  have lower := high_lower (ac.ac j) (by positivity : 0 ≤ 1/δ)
    (high_measurable μ (Q j) (1/δ)) Subset.rfl
  have upper := lower.trans ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  rw [one_div,inv_mul_le_iff₀ live,mul_one] at upper
  rwa [one_div]

end CutOverlaps.Signal
