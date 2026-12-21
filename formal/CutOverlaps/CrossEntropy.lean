import CutOverlaps.Prediction

/-! Cross entropy on finite partitions under finite measures.
When μ ≤ ν the excess cost of predicting μ with ν is bounded
by their difference in total mass, in natural information units. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def cross (μ ν : Measure Ω) (X Y : Cells Ω) :=
  ∑ U ∈ Y.parts, ∑ V ∈ X.parts,
    μ.real (U ∩ V) * (bits (ν.real (U ∩ V)) - bits (ν.real U))

theorem diagonal (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Cells Ω) :
    cross μ μ X Y = entropy μ univ X Y := by
  rw [entropy,Y.integral_sum μ MeasurableSet.univ (score_integrable μ univ X Y)]
  refine Finset.sum_congr rfl fun U hU => ?_
  rw [own_row μ X Y MeasurableSet.univ hU,univ_inter]

theorem cross_add (μ ν ξ : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (X Y : Cells Ω) :
    cross (μ+ν) ξ X Y = cross μ ξ X Y + cross ν ξ X Y := by
  have e (U : Set Ω) : (μ+ν).real U = μ.real U + ν.real U := by
    rw [measureReal_def,Measure.add_apply,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  simp only [cross,e,add_mul,Finset.sum_add_distrib]

theorem cross_lower (X Y : Cells Ω)
    (le : ∀ U ∈ Y.parts, ∀ V ∈ X.parts, μ.real (U ∩ V) ≤ ν.real (U ∩ V)) :
    entropy μ univ X Y ≤ cross μ ν X Y := by
  rw [←diagonal]
  refine Finset.sum_le_sum fun U hU => ?_
  exact relative_row X.parts (fun _ _ => measureReal_nonneg) (X.mass_sum μ (Y.part_meas hU))
    (le U hU) (X.mass_sum ν (Y.part_meas hU))

theorem log_cost {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * (bits a - bits b) ≤ (b-a) / Real.log 2 := by
  rcases ha.eq_or_lt with rfl|hp
  · rw [zero_mul,sub_zero]
    exact div_nonneg hab log_two_pos.le
  have p := hp.trans_le hab
  have t := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos p hp)) ha
  rw [Real.log_div p.ne' hp.ne',mul_sub a _ 1,mul_div_cancel₀ _ hp.ne',mul_one] at t
  rw [bits,bits,←sub_div,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ log_two_pos.le
  linarith only [t]

theorem cross_upper (X Y : Cells Ω)
    (le : ∀ U ∈ Y.parts, ∀ V ∈ X.parts, μ.real (U ∩ V) ≤ ν.real (U ∩ V)) :
    cross μ ν X Y ≤ entropy μ univ X Y +
      (ν.real univ - μ.real univ) / Real.log 2 := by
  have sum (ρ : Measure Ω) [IsFiniteMeasure ρ] : ∑ U ∈ Y.parts, ρ.real U = ρ.real univ := by
    simpa only [univ_inter] using Y.mass_sum ρ MeasurableSet.univ
  rw [←diagonal,cross,cross,←sum ν,←sum μ,←Finset.sum_sub_distrib,Finset.sum_div,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun U hU => ?_
  have m := Y.part_meas hU
  have row := X.mass_sum μ m
  have larger : μ.real U ≤ ν.real U := by
    rw [←row,←X.mass_sum ν m]
    exact Finset.sum_le_sum (le _ hU)
  refine le_trans ?_ (add_le_add le_rfl (log_cost measureReal_nonneg larger))
  rw [←row,Finset.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun V hV => ?_
  rcases (show 0 ≤ μ.real (U ∩ V) from measureReal_nonneg).eq_or_lt with z|pos
  · simp [←z]
  have b := Real.log_le_log pos (le U hU V hV)
  have c : bits (ν.real (U ∩ V)) ≤ bits (μ.real (U ∩ V)) :=
    div_le_div_of_nonneg_right (neg_le_neg b) log_two_pos.le
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [c]) pos.le

end CutOverlaps.Cells
