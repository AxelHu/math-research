import SliceOscillations.Certified.Width

/-! All endpoints and both width estimates are certified by integers on a common denominator. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Certified.Lattice

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches Strips

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def den : ℤ := 1610000

def scaled (a : ℤ) : ℝ := a / (den:ℝ)

theorem monotone : Monotone scaled := by
  intro l h a
  exact div_le_div_of_nonneg_right (by exact_mod_cast a) (by norm_num [den])

theorem left : scaled (-den) = -1 := by norm_num [scaled,den]

theorem right : scaled den = 1 := by norm_num [scaled,den]

def WidthOK (l h a w : ℤ) : Bool :=
  decide (0 < a ∧
    289*(den^2 + l^2) ≤ 15376*a^2 ∧
    289*(den^2 + h^2) ≤ 15376*a^2 ∧
    12*(161*den+73*h)+125*a ≤ 15625*w ∧
    12*(73*den-161*l)+125*a ≤ 15625*w)

theorem round {i a : ℤ} (b : 289*(den^2 + i^2) ≤ 15376*a^2) :
    (17/124:ℝ)^2 * (1+(scaled i)^2) ≤ (scaled a)^2 := by
  have c : (289:ℝ)*((den:ℝ)^2 + (i:ℝ)^2) ≤ 15376*(a:ℝ)^2 := by exact_mod_cast b
  norm_num [scaled,den] at c ⊢
  linarith

theorem circle {v : Circle} {t : ℝ} {l h a w : ℤ} (c : Chart.coordinate v t)
    (m : |t| ≤ 1) (b : t ∈ Icc (scaled l) (scaled h)) (p : WidthOK l h a w) :
    Scale.width v ≤ scaled a := by
  obtain ⟨j,u,g,_⟩ := of_decide_eq_true p
  have r : 0 < scaled a :=
    div_pos (by exact_mod_cast j) (by norm_num [den])
  rcases le_total 0 t with d|d
  · refine Scale.small v ?_ r (round g)
    rw [Chart.folded m c,abs_of_nonneg d]
    exact b.2
  refine Scale.small v (c := -scaled l) ?_ r ?_
  · rw [Chart.folded m c,abs_of_nonpos d]
    exact neg_le_neg b.1
  rw [neg_sq]
  exact round u

theorem strip {v : Circle} {t : ℝ} {l h a w : ℤ} (c : Chart.coordinate v t)
    (m : |t| ≤ 1) (b : t ∈ Icc (scaled l) (scaled h)) (p : WidthOK l h a w) :
    Signed.width v ≤ scaled w := by
  have u := circle c m b p
  have d := Width.formula c m
  have f := Width.cost_bound b.1 b.2
  obtain ⟨_,_,_,w₁,w₂⟩ := of_decide_eq_true p
  have q : (12:ℝ)*(161*(den:ℝ)+73*(h:ℝ))+125*(a:ℝ) ≤ 15625*(w:ℝ) := by
    exact_mod_cast w₁
  have r : (12:ℝ)*(73*(den:ℝ)-161*(l:ℝ))+125*(a:ℝ) ≤ 15625*(w:ℝ) := by
    exact_mod_cast w₂
  norm_num [scaled,den] at f u q r ⊢
  rcases f with x|x <;> linarith

end SliceOscillations.Certified.Lattice
