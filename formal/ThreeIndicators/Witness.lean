import ThreeIndicators.Measure
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Tactic.FinCases

/-! A seven-point probability space with the required equality masses. -/

noncomputable section
namespace ThreeIndicators
open Set MeasureTheory

def test₁ : Set (Fin 7) := {0,4,5,6}
def test₂ : Set (Fin 7) := {1,3,5,6}
def test₃ : Set (Fin 7) := {2,3,4,6}

theorem test₁_measurable : MeasurableSet test₁ :=
  (((measurableSet_singleton _).insert _).insert _).insert _
theorem test₂_measurable : MeasurableSet test₂ :=
  (((measurableSet_singleton _).insert _).insert _).insert _
theorem test₃_measurable : MeasurableSet test₃ :=
  (((measurableSet_singleton _).insert _).insert _).insert _

def sevenMeasure (a b c : ℝ) : Measure (Fin 7) :=
  ENNReal.ofReal a • Measure.dirac 0 + ENNReal.ofReal a • Measure.dirac 1 +
  ENNReal.ofReal a • Measure.dirac 2 + ENNReal.ofReal b • Measure.dirac 3 +
  ENNReal.ofReal b • Measure.dirac 4 + ENNReal.ofReal b • Measure.dirac 5 +
  ENNReal.ofReal c • Measure.dirac 6

variable {a b c : ℝ}

theorem seven_probability (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : a+a+a+b+b+b+c = 1) : IsProbabilityMeasure (sevenMeasure a b c) := by
  constructor
  have h₂ := add_nonneg ha ha
  have h₃ := add_nonneg h₂ ha
  have h₄ := add_nonneg h₃ hb
  have h₅ := add_nonneg h₄ hb
  have h₆ := add_nonneg h₅ hb
  simp only [sevenMeasure,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _),mul_one,← ENNReal.ofReal_add ha ha,
    ← ENNReal.ofReal_add h₂ ha,← ENNReal.ofReal_add h₃ hb,← ENNReal.ofReal_add h₄ hb,
    ← ENNReal.ofReal_add h₅ hb,← ENNReal.ofReal_add h₆ hc,he,ENNReal.ofReal_one]

theorem seven_regions (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    regions (sevenMeasure a b c) test₁ test₂ test₃ = ⟨a,a,a,b,b,b,c⟩ := by
  have h₀ : test₁ \ (test₂ ∪ test₃) = {0} := by
    ext i
    simp [test₁,test₂,test₃]
    fin_cases i <;> decide
  have h₁ : test₂ \ (test₃ ∪ test₁) = {1} := by
    ext i
    simp [test₁,test₂,test₃]
    fin_cases i <;> decide
  have h₂ : test₃ \ (test₁ ∪ test₂) = {2} := by
    ext i
    simp [test₁,test₂,test₃]
    fin_cases i <;> decide
  have h₃ : (test₂ ∩ test₃) \ test₁ = {3} := by
    ext i
    simp [test₁,test₂,test₃]
    fin_cases i <;> decide
  have h₄ : (test₃ ∩ test₁) \ test₂ = {4} := by
    ext i
    simp [test₁,test₂,test₃]
    fin_cases i <;> decide
  have h₅ : (test₁ ∩ test₂) \ test₃ = {5} := by
    ext i
    simp [test₁,test₂,test₃]
    fin_cases i <;> decide
  have h₆ : test₁ ∩ test₂ ∩ test₃ = {6} := by
    ext i
    simp [test₁,test₂,test₃]
    fin_cases i <;> decide
  rw [regions,h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  norm_num [sevenMeasure,Measure.real,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply,Set.indicator,Fin.ext_iff,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,ENNReal.toReal_ofReal hc]

theorem probability_witness :
    ∃ (μ : Measure (Fin 7)) (k : ℝ), IsProbabilityMeasure μ ∧ 0 < k ∧
      regions μ test₁ test₂ test₃ = optimal k := by
  obtain ⟨ha,hb,hc⟩ := masses_positive
  let k := (3*g₃+3*(g₂-g₃)+(g₁-2*g₂+g₃))⁻¹
  have hk : 0 < k := by unfold k; positivity
  have h₁ := (mul_pos hk ha).le
  have h₂ := (mul_pos hk hb).le
  have h₃ := (mul_pos hk hc).le
  have he : k*g₃+k*g₃+k*g₃+k*(g₂-g₃)+k*(g₂-g₃)+k*(g₂-g₃)+k*(g₁-2*g₂+g₃) = 1 := by
    calc
      _ = k*(3*g₃+3*(g₂-g₃)+(g₁-2*g₂+g₃)) := by ring
      _ = 1 := inv_mul_cancel₀ (by positivity)
  exact ⟨_,k,seven_probability h₁ h₂ h₃ he,hk,seven_regions h₁ h₂ h₃⟩

end ThreeIndicators
