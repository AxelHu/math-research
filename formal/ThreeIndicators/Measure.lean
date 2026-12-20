import ThreeIndicators.Rigidity
import ThreeIndicators.Integral
import ThreeIndicators.Denominator

/-! The ratio and all equality cases for arbitrary measurable tests. -/

noncomputable section
namespace ThreeIndicators
open Set MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {T U V : Set Ω} {x y z k : ℝ} {μ : Measure Ω}

def ratio (μ : Measure Ω) (x y z : ℝ) (T U V : Set Ω) : ℝ :=
  ((rootIntegral μ x y z T U V)^2 / 3) / sSup (assignments μ x y z T U V)

variable [IsFiniteMeasure μ]

theorem ratio_eq (μ : Measure Ω) [IsFiniteMeasure μ] (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (hT : MeasurableSet T) (hU : MeasurableSet U) (hV : MeasurableSet V) :
    3*ratio μ x y z T U V =
      (score x y z (regions μ T U V))^2 / sSup (assignments μ x y z T U V) := by
  rw [ratio,integral_score μ hx hy hz hT hU hV]
  ring

theorem ratio_le_clock (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hT : MeasurableSet T) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hd : 0 < sSup (assignments μ x y z T U V)) :
    3 * ratio μ x y z T U V ≤ clock x y z := by
  rw [ratio_eq μ hx hy hz hT hU hV,div_le_iff₀ hd]
  exact score_le_clock hx hy hz hd (maximum_bound μ x y z hT hU hV)

theorem measurable_bound (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x)
    (hT : MeasurableSet T) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hd : 0 < sSup (assignments μ x y z T U V)) :
    3 * ratio μ x y z T U V ≤ gain - chi * penalty x y z :=
  (ratio_le_clock ((hz.trans_le hyz).trans_le hxy) (hz.trans_le hyz) hz hT hU hV hd).trans
    (clock_bound hz hyz hxy)

theorem optimal_supremum (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (hm : regions μ T U V = optimal k) (x : ℝ) :
    sSup (assignments μ x x x T U V) = (x*k)^2*gain := by
  apply le_antisymm
  · rw [(assignment_maximum μ x x x hT hU hV).csSup_eq,best_le,
      ← covers_iff μ _ _ _ _ hT hU hV,hm]
    exact optimal_assignments x k
  · have h := maximum_bound μ x x x hT hU hV
    simp only [hm,assignmentBound,rotate_optimal,loads_optimal] at h
    exact (optimal_cost x k).symm.le.trans h.ijk

theorem optimal_ratio (hx : 0 < x) (hT : MeasurableSet T) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (hk : 0 < k) (hm : regions μ T U V = optimal k) :
    3*ratio μ x x x T U V = gain := by
  rw [ratio_eq μ hx hx hx hT hU hV,optimal_supremum hT hU hV hm,hm]
  exact score_eq_gain hx hk

theorem measurable_rigidity (hz : 0 < z) (hyz : z ≤ y) (hxy : y ≤ x)
    (hT : MeasurableSet T) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (hd : 0 < sSup (assignments μ x y z T U V)) :
    3 * ratio μ x y z T U V = gain ↔
      x = y ∧ y = z ∧ ∃ k > 0, regions μ T U V = optimal k := by
  constructor
  · intro he
    rw [ratio_eq μ ((hz.trans_le hyz).trans_le hxy) (hz.trans_le hyz) hz hT hU hV] at he
    exact finite_rigidity hz hyz hxy hd measureReal_nonneg
      (maximum_bound μ x y z hT hU hV) he
  · rintro ⟨rfl,rfl,k,hk,hm⟩
    exact optimal_ratio hz hT hU hV hk hm

end ThreeIndicators
