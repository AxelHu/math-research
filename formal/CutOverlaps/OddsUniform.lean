import CutOverlaps.OddsEnergy

/-! Independence separates the two odds profiles at
each fixed displacement from the first observation. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Odds
open Narrow

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {C : Set Ω} {U V : Ω → ℝ}

theorem one (live : 0 < μ.real C) (U : Ω → ℝ) (b : Bool) (u : ℝ) :
    (∫ x in C, profile μ C U b (U x) u ∂μ) ≤ 3*Real.sqrt (2*tail μ C U b u) := by
  by_cases hit : before b 0 u
  · rw [sum_rule,←deficit_eq μ C U b hit]
    simp only [profile,if_pos hit]
    exact estimate _ U _ (weight_nn μ C) live (sum_rule_one μ C)
      (eligible μ C U hit) (fun _ => cdf_le _ _ _ _ _)
  simp only [profile,if_neg hit,integral_zero]
  positivity

def cost (μ : Measure Ω) (C : Set Ω) (U V : Ω → ℝ) (b : Bool) (u : ℝ) :=
  ∑ x, weight μ C x * flow μ C U V b x u

omit [MeasurableSingletonClass Ω] [IsFiniteMeasure μ] in
theorem cost_nn (b : Bool) (u : ℝ) : 0 ≤ cost μ C U V b u :=
  sum_nonneg fun _ _ => mul_nonneg (weight_nn _ _ _) (flow_nn ..)

theorem pair_bound (live : 0 < μ.real C) (ind : apart μ C U V) (b : Bool) (u : ℝ) :
    μ.real C * cost μ C U V b u ≤
      9*Real.sqrt (2*tail μ C U b u)*Real.sqrt (2*tail μ C V b u) := by
  have h := ind (fun z => profile μ C U b z u) (fun z => profile μ C V b z u)
  rw [sum_rule μ C] at h
  refine h.le.trans ?_
  exact (mul_le_mul (one live U b u) (one live V b u)
    (integral_nonneg fun _ => profile_nn ..) (by positivity)).trans_eq (by ring)

theorem quadratic (live : 0 < μ.real C) (ind : apart μ C U V) (b : Bool) (u r : ℝ) :
    μ.real C * cost μ C U V b u * r ≤
      9*((r*r)*tail μ C U b u + tail μ C V b u) := by
  have a := tail_nn μ C U b u
  have d := tail_nn μ C V b u
  rcases le_total r 0 with neg|pos
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg live.le (cost_nn b u)) neg).trans
      (by rw [←sq]; positivity)
  have h := sq_nonneg (r*Real.sqrt (2*tail μ C U b u) - Real.sqrt (2*tail μ C V b u))
  rw [sub_sq,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)] at h
  linarith only [h,mul_le_mul_of_nonneg_right (pair_bound live ind b u) pos]

end CutOverlaps.Dictionary.Odds
