import CutOverlaps.AngleThreshold
import CutOverlaps.AngleLists

/-! Two orientations of the same product. The true proposal is
estimated for each sampled word. The flag and the list bound
are estimated for each tail. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Angles

variable {Γ Ω : Type*} [MeasurableSpace Γ] [MeasurableSpace Ω]
    {γ : Measure Γ} [IsProbabilityMeasure γ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {E : Set (Γ × Ω)} {c : ℝ}

def rows (E : Set (Γ × Ω)) (g : Γ) := {y | (g,y) ∈ E}

def cols (E : Set (Γ × Ω)) (y : Ω) := {g | (g,y) ∈ E}

theorem row_lower (mE : MeasurableSet E) (h : ∀ g, c ≤ ν.real (rows E g)) :
    c ≤ (γ.prod ν).real E := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  rw [Measure.prod_apply mE]
  refine (show ENNReal.ofReal c = ∫⁻ _ : Γ, ENNReal.ofReal c ∂γ by simp).le.trans ?_
  exact lintegral_mono fun g => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top ν _)).mpr (h g)

theorem col_upper (mE : MeasurableSet E) (nn : 0 ≤ c) (h : ∀ y, γ.real (cols E y) ≤ c) :
    (γ.prod ν).real E ≤ c := by
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) nn).mp
  rw [Measure.prod_apply_symm mE]
  refine le_trans ?_ (show (∫⁻ _ : Ω, ENNReal.ofReal c ∂ν) = ENNReal.ofReal c by simp).le
  exact lintegral_mono fun y => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top γ _) nn).mpr (h y)

end CutOverlaps.Angles
