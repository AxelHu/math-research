import MobiusOverlaps.Truncation
import Mathlib.MeasureTheory.Measure.Real

/-! Local domination on a measurable part of an atom. Truncation
costs only the tail on that atom. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped ENNReal
namespace CutOverlaps

variable {X : Type*} [MeasurableSpace X]

def high (P Q : Measure X) (D : ℝ) : Set X :=
  {x | ENNReal.ofReal D < Q.rnDeriv P x}

theorem high_measurable (P Q : Measure X) (D : ℝ) :
    MeasurableSet (high P Q D) :=
  measurableSet_lt measurable_const (Q.measurable_rnDeriv P)

variable {P Q : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure Q]

omit [IsFiniteMeasure P] in
theorem choose_high (ac : Q ≪ P) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ Q.real (high P Q D) < η := by
  obtain ⟨n,hn,small⟩ := ((eventually_ge_atTop 1).and
    ((tail_tends_to_zero ac).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη)))).exists
  refine ⟨n,by exact_mod_cast hn,?_⟩
  simpa only [measureReal_def,high,ENNReal.ofReal_natCast,excess] using
    ENNReal.toReal_lt_of_lt_ofReal small

theorem localized (ac : Q ≪ P) {D : ℝ} (hD : 0 ≤ D) {E W : Set X}
    (hE : MeasurableSet E) (sub : E ⊆ W) :
    Q.real E ≤ D * P.real E + Q.real (high P Q D ∩ W) := by
  have hf := hE.diff (high_measurable P Q D)
  have bound : Q (E \ high P Q D) ≤ ENNReal.ofReal D * P (E \ high P Q D) := by
    calc
      _ = ∫⁻ x in E \ high P Q D, Q.rnDeriv P x ∂P := by
        rw [←withDensity_apply _ hf,Q.withDensity_rnDeriv_eq P ac]
      _ ≤ ∫⁻ _ in E \ high P Q D, ENNReal.ofReal D ∂P := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hf] with x hx
        exact le_of_not_gt hx.2
      _ = _ := setLIntegral_const _ _
  have b := ENNReal.toReal_mono (by finiteness) bound
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hD] at b
  calc
    _ ≤ Q.real ((E \ high P Q D) ∪ (high P Q D ∩ W)) := by
      refine measureReal_mono ?_
      intro x hx
      by_cases h : x ∈ high P Q D
      · exact Or.inr ⟨h,sub hx⟩
      · exact Or.inl ⟨hx,h⟩
    _ ≤ _ := (measureReal_union_le _ _).trans (add_le_add
      (b.trans (mul_le_mul_of_nonneg_left (measureReal_mono diff_subset) hD)) le_rfl)

theorem high_lower (ac : Q ≪ P) {D : ℝ} (hD : 0 ≤ D) {E : Set X}
    (hE : MeasurableSet E) (sub : E ⊆ high P Q D) : D * P.real E ≤ Q.real E := by
  have bound : ENNReal.ofReal D * P E ≤ Q E := by
    calc
      _ = ∫⁻ _ in E, ENNReal.ofReal D ∂P := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in E, Q.rnDeriv P x ∂P := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hE] with x hx
        exact le_of_lt (sub hx)
      _ = _ := by rw [←withDensity_apply _ hE,Q.withDensity_rnDeriv_eq P ac]
  have b := ENNReal.toReal_mono (measure_ne_top _ _) bound
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hD] at b

end CutOverlaps
