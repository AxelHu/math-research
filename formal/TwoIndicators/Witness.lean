import TwoIndicators.Equal
import TwoIndicators.Model

/-!
A rational-height strict improvement. The test weights are 4/5 and 1/5.
The disjoint scale is 65, and the raw masses are 11, 4, 10 at heights
9, 16. A rational supporting direction (4/5, 3/5) suffices to separate
this model from *every* equal-cost one. No decimal approximations occur.
-/

noncomputable section
namespace TwoIndicators

def rootOneFifth : ℝ := Real.sqrt (1/5)

theorem fifth_pos : 0 < rootOneFifth := by unfold rootOneFifth; positivity

theorem fifth_sq : rootOneFifth ^ (2 : ℕ) = 1/5 := Real.sq_sqrt (by norm_num)

theorem witness_weights :
    Arc 2 (2*rootOneFifth) rootOneFifth ∧
    (2*rootOneFifth)^(2:ℝ) = 4/5 ∧ rootOneFifth^(2:ℝ) = 1/5 := by
  have h := fifth_pos
  have h₁ : (2*rootOneFifth)^(2:ℝ) = 4/5 := by
    rw [Real.rpow_two, mul_pow, fifth_sq]
    norm_num
  have h₂ : rootOneFifth^(2:ℝ) = 1/5 := by rw [Real.rpow_two, fifth_sq]
  exact ⟨⟨by positivity,h,by rw [h₁,h₂]; norm_num⟩,h₁,h₂⟩

theorem witness_feasible :
    Feasible 2 (33/65) (16/65) (30/65) (40/65) := by
  constructor <;> norm_num [Real.rpow_two]

theorem witness_unscaled :
    disjointCost 2 (3*11) (4*4) (3*10) (4*10) = 4225 := by
  norm_num [disjointCost, Real.rpow_two]

theorem witness_lower :
    154/65 * rootOneFifth ≤ mixture 2 (2*rootOneFifth) rootOneFifth (33/65) (16/65) (30/65) (40/65) := by
  have h := fifth_pos
  have hs := two_holder_unit Real.HolderConjugate.two_two
    (show 0 ≤ 2*rootOneFifth*(30/65) by positivity)
    (show 0 ≤ rootOneFifth*(40/65) by positivity)
    (show (0:ℝ) ≤ 4/5 by norm_num) (show (0:ℝ) ≤ 3/5 by norm_num)
    (by norm_num [Real.rpow_two])
  unfold mixture
  linarith only [hs]

theorem witness_gap :
    1 + (2*rootOneFifth + rootOneFifth - 1)^(2:ℝ) <
      mixture 2 (2*rootOneFifth) rootOneFifth (33/65) (16/65) (30/65) (40/65) ^ (2:ℝ) := by
  have h := fifth_pos
  have hlo : 447/1000 < rootOneFifth := by
    by_contra! h'
    nlinarith [fifth_sq]
  apply lt_of_lt_of_le _ (Real.rpow_le_rpow (by positivity) witness_lower (by norm_num))
  rw [Real.rpow_two, Real.rpow_two]
  linarith only [fifth_sq, hlo]

/-- Section 5, with a universal quantifier over normalized equal-cost data. -/
theorem strict_improvement {A B U : ℝ} (f : Feasible 2 A B U U) :
    mixture 2 (2*rootOneFifth) rootOneFifth A B U U ^ (2:ℝ) <
      mixture 2 (2*rootOneFifth) rootOneFifth (33/65) (16/65) (30/65) (40/65) ^ (2:ℝ) := by
  have h := equal_cost_maximum Real.HolderConjugate.two_two witness_weights.1
  exact lt_of_le_of_lt (h.2 ⟨A,B,U,f,rfl⟩) witness_gap

end TwoIndicators
