import LinearRate.Energy

/-! Two replacements of the law. The correction from the second
replacement is bounded by the square cost of the two endpoint lists. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

def factor (p : ℝ) : ℝ := max (1/2) (1 - 3 * Real.sqrt (2*p) / 8)

theorem factor_le (p : ℝ) : factor p ≤ 1 := by
  unfold factor
  exact max_le (by norm_num) (sub_le_self _ (by positivity))

theorem factor_half (p : ℝ) : 1/2 ≤ factor p := le_max_left _ _

theorem factor_pos (p : ℝ) : 0 < factor p :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (factor_half p)

theorem factor_antitone : Antitone factor := by
  intro p q h
  have hr := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  exact max_le_max le_rfl (by linarith only [hr])

variable {X : Type*} [Lattice X] (D : Dimension X)
  [OrderTop X] [MeasurableSpace X] (op : Operations X)
  (μ ν : ProbabilityMeasure X)

include op in
theorem mixed_comm (hd : Measurable D.dim) :
    (∫ x, average D ν x ∂(μ : Measure X)) = ∫ y, average D μ y ∂(ν : Measure X) := by
  have hi : Integrable (Function.uncurry (deficit D)) ((μ : Measure X).prod (ν : Measure X)) :=
    bounded_integrable (joint_deficit D op hd) (fun z => deficit_nonneg D z.1 z.2)
      (fun z => deficit_le D z.1 z.2) _
  unfold average
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => integral_congr_ae
    (Filter.Eventually.of_forall fun x => deficit_comm D x y)

theorem one_replacement (hd : Measurable D.dim) :
    totalCharge D μ ν ≤ 2 * ((∫ x, average D ν x ∂(μ : Measure X)) -
      ∫ x, average D ν x ∂(op.uncross μ : Measure X)) := by
  obtain ⟨hi, he⟩ := op.change_formula μ (average_test D op ν hd)
  have hc (i : ℕ) := charge_test D op ν hd i (pairLaw μ)
  have h := integral_mono (integrable_finset_sum (indices D) (fun i _ => hc i)) hi.neg
    (show (fun z => ∑ i ∈ indices D, charge D ν i z) ≤ -change (average D ν)
      from average_slack D op ν hd)
  change totalCharge D μ ν ≤ ∫ z, -change (average D ν) z ∂pairLaw μ at h
  rw [integral_neg, pairLaw, he] at h
  linarith only [h]

theorem two_replacements (hd : Measurable D.dim) :
    totalCharge D μ μ + totalCharge D μ (op.uncross μ) ≤
      2 * (potential D μ - potential D (op.uncross μ)) := by
  have h := one_replacement D op μ (op.uncross μ) hd
  rw [mixed_comm D op μ (op.uncross μ) hd] at h
  unfold potential
  linarith only [one_replacement D op μ μ hd, h]

theorem decrement (hd : Measurable D.dim) :
    factor ((pairLaw μ).real (crossings X)) * totalCharge D μ μ ≤
      potential D μ - potential D (op.uncross μ) := by
  have h := two_replacements D op μ hd
  have hf := charge_energy D op μ hd
  have he := energy_le D μ
  have hs := squares_le D op μ hd
  rw [factor, max_mul_of_nonneg _ _ (totalCharge_nonneg D μ μ)]
  apply max_le
  · linarith only [h, totalCharge_nonneg D μ (op.uncross μ)]
  linarith only [h, hf, he, hs]

theorem balanced_tangent (hd : Measurable D.dim) {g t : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ factor ((pairLaw μ).real (crossings X))) (ht : 0 ≤ t) :
    g * (t * potential D μ - ((D.dim ⊤ - 1 : ℕ) : ℝ) * (t^3 / 6)) ≤
      potential D μ - potential D (op.uncross μ) :=
  (mul_le_mul_of_nonneg_left (totalCharge_tangent D op μ hd ht) hg).trans
    ((mul_le_mul_of_nonneg_right hg' (totalCharge_nonneg D μ μ)).trans (decrement D op μ hd))

end LinearRate
