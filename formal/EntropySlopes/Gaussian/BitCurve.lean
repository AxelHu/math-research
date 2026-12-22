import EntropySlopes.Gaussian.Comparison

/-!
# A noise curve in bits, including the full deficit budget

Time for the two summands is t log 2. Time for their sum is
(t - 1/2) log 2, which accounts for the variance normalization.
-/

open Real Finset Filter EntropyIncrements
open scoped Topology
noncomputable section

namespace EntropySlopes.Gaussian

namespace Pair

variable {H : ℝ} {L : Bool → ℝ} (P : RealData (fun _ => 1) H L)

def bits (t : ℝ) :=
  ((P.part true).F (binaryTime t) + (P.part false).F (binaryTime t))/2/log 2

def loss (t : ℝ) := P.full.F (combinedTime t)/log 2 - bits P t

theorem log2_pos : 0 < log 2 := Real.log_pos (by norm_num)

theorem bits_deriv (t : ℝ) : HasDerivAt (bits P) (1-m P t) t := by
  have hd : HasDerivAt binaryTime (log 2) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (log 2)
  have he (j : Bool) := ((P.part j).derivative (binaryTime t)).comp t hd
  convert (((he true).fun_add (he false)).div_const 2).div_const (log 2) using 1
  have hl := log2_pos
  unfold m
  field_simp
  ring

theorem loss_deriv (t : ℝ) : HasDerivAt (loss P) (m P t-x P t) t := by
  have hd : HasDerivAt combinedTime (log 2) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (log 2)).sub_const (log 2/2)
  have he := (P.full.derivative (combinedTime t)).comp t hd
  convert (he.div_const (log 2)).fun_sub (bits_deriv P t) using 1
  rw [mul_div_cancel_right₀ _ log2_pos.ne']
  unfold x
  ring

def curve : NoiseCurve 1 where
  entropy := bits P
  deficit := loss P
  slope t := 1-m P t
  rate t := m P t-x P t
  eig t _ := m P t
  entropy_deriv := bits_deriv P
  deficit_deriv := loss_deriv P
  rate_nonneg t := sub_nonneg.mpr (monotone_score P t)
  eig_range t _ := m_unit P t
  slope_trace t := by simp
  trace t u hu hd := by
    simp only [Fin.sum_univ_one]
    linarith only [compare P t u hu hd,monotone_score P t]

theorem loss_increasing : Monotone (loss P) :=
  monotone_of_hasDerivAt_nonneg (loss_deriv P) (fun t => sub_nonneg.mpr (monotone_score P t))

theorem loss_start : Tendsto (loss P) atBot (𝓝 0) := by
  have ht : Tendsto binaryTime atBot atBot := tendsto_id.const_mul_atBot log2_pos
  have hu : Tendsto combinedTime atBot atBot := by
    simpa only [combinedTime,sub_eq_add_neg] using
      tendsto_atBot_add_const_right atBot (-(log 2/2)) ht
  have he := (((P.part true).start.comp ht).add ((P.part false).start.comp ht)).div_const 2
  simpa only [zero_add,zero_div,sub_zero] using
    ((P.full.start.comp hu).div_const (log 2)).sub (he.div_const (log 2))

theorem loss_end :
    Tendsto (loss P) atTop (𝓝 (H/log 2 - (L true+L false)/2/log 2)) := by
  have ht : Tendsto binaryTime atTop atTop := tendsto_id.const_mul_atTop log2_pos
  have hu : Tendsto combinedTime atTop atTop := by
    simpa only [combinedTime,sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-(log 2/2)) ht
  have he := (((P.part true).finish.comp ht).add ((P.part false).finish.comp ht)).div_const 2
  exact ((P.full.finish.comp hu).div_const (log 2)).sub (he.div_const (log 2))

theorem deficit_bound (t : ℝ) :
    (curve P).deficit t - (curve P).deficit 0 ≤ H/log 2 - (L true+L false)/2/log 2 := by
  have hz : 0 ≤ loss P 0 := le_of_tendsto (loss_start P)
    ((eventually_le_atBot 0).mono (fun _ he => loss_increasing P he))
  exact (sub_le_self (loss P t) hz).trans (ge_of_tendsto (loss_end P)
    ((eventually_ge_atTop t).mono (fun _ he => loss_increasing P he)))

end Pair
end EntropySlopes.Gaussian
