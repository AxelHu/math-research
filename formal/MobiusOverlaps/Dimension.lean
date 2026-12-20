import MobiusOverlaps.Pieces
import MobiusOverlaps.Crossing

/-! A direct upper bound for the actual Hausdorff dimension,
independent of any general dimension formula. -/

noncomputable section
open MeasureTheory Set Metric Filter Topology Real
open scoped ENNReal NNReal
namespace MobiusOverlaps.Example

def exponent : ℝ≥0 := ⟨log 2 / log 9,(div_pos log_two_pos log_nine_pos).le⟩

theorem balance : (1/9 : ℝ)^(exponent : ℝ) = 1/2 := by
  rw [rpow_def_of_pos (by norm_num),one_div,log_inv]
  have e : -log 9 * (exponent : ℝ) = -log 2 := by
    change -log 9 * (log 2 / log 9) = -log 2
    rw [neg_mul,mul_div_cancel₀ _ log_nine_pos.ne']
  rw [e,exp_neg,exp_log (by norm_num),one_div]

theorem radius_limit : Tendsto (fun n : ℕ => (1/9 : ℝ)^n * 2) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/9 : ℝ))
    (by norm_num) (by norm_num)).mul_const 2

theorem cost_at_depth (n : ℕ) :
    ∑ u : Bits n, ediam (piece n u) ^ (exponent : ℝ) ≤ ENNReal.ofReal ((2 : ℝ)^(exponent : ℝ)) := by
  have a : ((1/9 : ℝ)^n * 2) ^ (exponent : ℝ) =
      (1/2 : ℝ)^n * (2 : ℝ)^(exponent : ℝ) := by
    rw [mul_rpow (by positivity) (by positivity),←rpow_natCast_mul (by positivity),
      mul_comm (n : ℝ),rpow_mul_natCast (by positivity),balance]
  calc
    _ ≤ ∑ _u : Bits n, ENNReal.ofReal (((1/9 : ℝ)^n * 2)^(exponent : ℝ)) := by
      refine Finset.sum_le_sum fun u _ => ?_
      exact (ENNReal.rpow_le_rpow (piece_diam n u) exponent.property).trans_eq
        (ENNReal.ofReal_rpow_of_nonneg (by positivity) exponent.property)
    _ = _ := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),Finset.sum_const,
        Finset.card_univ,bits_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,a,
        ←mul_assoc,←mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,one_mul]

theorem actual_dimension :
    dimH compactSet ≤ ENNReal.ofReal (log 2 / log 9) := by
  have ht := ENNReal.tendsto_ofReal radius_limit
  rw [ENNReal.ofReal_zero] at ht
  have bound := Measure.hausdorffMeasure_le_liminf_sum (exponent : ℝ) compactSet _ ht piece
    (Eventually.of_forall piece_diam) (Eventually.of_forall piece_cover)
  have h := bound.trans (liminf_le_of_frequently_le' (Eventually.of_forall cost_at_depth).frequently)
  have d := dimH_le_of_hausdorffMeasure_ne_top (d := exponent)
    (h.trans_lt ENNReal.ofReal_lt_top).ne
  simpa only [exponent,ENNReal.coe_nnreal_eq] using d

end MobiusOverlaps.Example
