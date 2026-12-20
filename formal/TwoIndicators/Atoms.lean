import TwoIndicators.Reduction
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! The reverse direction. Realize the four scaled masses on a
genuine probability space with three points and two positive heights. -/

noncomputable section
namespace TwoIndicators

open Set MeasureTheory

variable {x y z p q A B U V : ℝ}

def threeMeasure (x y z : ℝ) : Measure (Fin 3) :=
  ENNReal.ofReal x • Measure.dirac 0 +
    ENNReal.ofReal y • Measure.dirac 1 + ENNReal.ofReal z • Measure.dirac 2

def firstTest : Set (Fin 3) := {0,2}
def secondTest : Set (Fin 3) := {1,2}

theorem first_measurable : MeasurableSet firstTest :=
  (measurableSet_singleton _).insert _

theorem second_measurable : MeasurableSet secondTest :=
  (measurableSet_singleton _).insert _

theorem three_probability (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (he : x+y+z=1) :
    IsProbabilityMeasure (threeMeasure x y z) := by
  constructor
  simp only [threeMeasure,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
    Measure.dirac_apply_of_mem (mem_univ _),mul_one,← ENNReal.ofReal_add hx hy,
    ← ENNReal.ofReal_add (add_nonneg hx hy) hz,he,ENNReal.ofReal_one]

theorem three_masses (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (threeMeasure x y z).real (firstTest \ secondTest) = x ∧
    (threeMeasure x y z).real (secondTest \ firstTest) = y ∧
    (threeMeasure x y z).real (firstTest ∩ secondTest) = z := by
  have h₀ : (0 : Fin 3) ≠ 2 := by decide
  have h₁ : (1 : Fin 3) ≠ 2 := by decide
  norm_num [h₀,h₁,threeMeasure,Measure.real,firstTest,secondTest,Measure.add_apply,
    Measure.smul_apply,smul_eq_mul,Measure.dirac_apply,Set.indicator,
    ENNReal.toReal_ofReal hx,ENNReal.toReal_ofReal hy,ENNReal.toReal_ofReal hz]

theorem probability_coordinates (hp : 0 < p) (f : Feasible q A B U V) :
    ∃ (μ : Measure (Fin 3)) (h g : ℝ), IsProbabilityMeasure μ ∧ 0 < h ∧ 0 < g ∧
      (U = V → h = g) ∧ h^p⁻¹ * μ.real (firstTest \ secondTest) = A ∧
      g^p⁻¹ * μ.real (secondTest \ firstTest) = B ∧
      h^p⁻¹ * μ.real (firstTest ∩ secondTest) = U ∧
      g^p⁻¹ * μ.real (firstTest ∩ secondTest) = V := by
  have hu := f.first
  have hv := f.second
  have ha := div_nonneg f.left hu.le
  have hb := div_nonneg f.right hv.le
  let z := (A/U+B/V+1)⁻¹
  have hz : 0 < z := inv_pos.mpr (add_pos_of_nonneg_of_pos (add_nonneg ha hb) zero_lt_one)
  have hx := mul_nonneg hz.le ha
  have hy := mul_nonneg hz.le hb
  have he : z*(A/U)+z*(B/V)+z = 1 := by
    rw [show z*(A/U)+z*(B/V)+z = z*(A/U+B/V+1) by ring]
    exact inv_mul_cancel₀ (by positivity)
  obtain ⟨h₁,h₂,h₃⟩ := three_masses hx hy hz.le
  have h := div_pos hu hz
  have g := div_pos hv hz
  refine ⟨_,(U/z)^p,(V/z)^p,three_probability hx hy hz.le he,
    Real.rpow_pos_of_pos h _,Real.rpow_pos_of_pos g _,fun huv => by rw [huv],?_⟩
  rw [Real.rpow_rpow_inv h.le hp.ne',Real.rpow_rpow_inv g.le hp.ne',h₁,h₂,h₃]
  exact ⟨by field_simp,by field_simp,div_mul_cancel₀ _ hz.ne',div_mul_cancel₀ _ hz.ne'⟩

end TwoIndicators
