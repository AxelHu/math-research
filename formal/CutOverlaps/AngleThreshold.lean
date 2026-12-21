import CutOverlaps.AngleCosts

/-! A high entropy partition has few heavy cells in probability.
A low entropy partition puts a fixed mass on the heavy children.
The two bounds allow any measurable probability space. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Angles
open Components Cells

variable {Ω : Type*} [MeasurableSpace Ω] {X Y : Cells Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {t c δ : ℝ}

theorem cell_ceiling (μ : Measure Ω) [IsFiniteMeasure μ] {E : Set Ω} (mE : MeasurableSet E)
    (X Y : Cells Ω) (card : X.parts.card * tolerance c ≤ 1) :
    entropy μ E X Y ≤ μ.real E * c := by
  have one : ∑ _ ∈ X.parts, tolerance c ≤ 1 := by
    rwa [Finset.sum_const,nsmul_eq_mul]
  rw [entropy,Y.integral_sum μ mE (score_integrable μ E X Y),←Y.mass_sum μ mE,Finset.sum_mul]
  refine Finset.sum_le_sum fun U hU => ?_
  rw [own_row μ X Y mE hU]
  have total := X.mass_sum μ (mE.inter (Y.part_meas hU))
  have a := gibbs_row X.parts (fun _ _ => measureReal_nonneg) total
    (fun _ _ => (tolerance_pos c).le) one (fun _ _ _ => tolerance_pos _)
  exact a.trans_eq (by rw [bits_tolerance,←Finset.sum_mul,total])

theorem heavy_cost (μ : Measure Ω) [IsFiniteMeasure μ] (X Y : Cells Ω) (t : ℝ) :
    entropy μ (heavy μ X Y t) X Y ≤ μ.real (heavy μ X Y t) * t := by
  have m := heavy_measurable μ X Y t
  rw [entropy,←smul_eq_mul,←setIntegral_const]
  exact setIntegral_mono_on (score_integrable μ _ _ _).integrableOn
    ((integrable_const _).integrableOn) m heavy_score

theorem flag_cost (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Cells Ω) (t : ℝ)
    (card : X.parts.card * tolerance c ≤ 1) :
    entropy μ univ X Y ≤ c + 1 - μ.real (heavy μ X Y t) * (c-t) := by
  have m := heavy_measurable μ X Y t
  have split := reveal μ m X Y (Y.pair X) (fst _ _) (snd _ _)
  have one := binary_bound μ _ Y (flag_size m)
  rw [probReal_univ] at one
  have rest := cell_ceiling μ m.compl X Y card
  rw [probReal_compl_eq_one_sub m] at rest
  linarith only [split,one,rest,heavy_cost μ X Y t,
    entropy_nonneg μ MeasurableSet.univ (flag _ m) (Y.pair X)]

omit [IsFiniteMeasure μ] in
theorem few_flagged [IsProbabilityMeasure μ] (card : X.parts.card * tolerance c ≤ 1)
    (gap : t < c) (rich : c + 1 - δ * (c-t) ≤ entropy μ univ X Y) :
    μ.real (heavy μ X Y t) ≤ δ := by
  have lower := rich.trans (flag_cost μ X Y t card)
  exact le_of_mul_le_mul_right (by linarith only [lower]) (sub_pos.mpr gap)

omit [IsFiniteMeasure μ] in
theorem many_heavy [IsProbabilityMeasure μ] (pos : 0 < t)
    (sparse : entropy μ univ X Y ≤ (1-δ)*t) :
    δ ≤ μ.real (heavy μ X Y t) := by
  have upper := (light_cost μ X Y t).trans sparse
  rw [probReal_compl_eq_one_sub (heavy_measurable _ _ _ _)] at upper
  exact le_of_mul_le_mul_right (by linarith only [upper]) pos

end CutOverlaps.Angles
