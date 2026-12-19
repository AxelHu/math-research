import MultiplicativeConvolutions.AveragedOriginalClockEntropy

/-! The canonical finite grid from the actual observation has at
most exponentially many labels at depth t, giving linear entropy
growth with an explicit finite coefficient. -/
noncomputable section
namespace MultiplicativeConvolutions.EntropyGridGrowth

open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.OriginalClockBlockEntropy
open MultiplicativeConvolutions.AveragedOriginalClockEntropy

theorem log_grid_growth (J : Type*) [Fintype J] (B : ℕ) {t : ℝ} (ht : 0≤t) :
    logGridSize J B t ≤ (Fintype.card J:ℝ)*(t+Real.log (4*(B:ℝ)+3)) := by
  unfold logGridSize
  rw [card_gridWord,Nat.cast_pow,Real.log_pow]
  have hB : 0≤(B:ℝ) := by positivity
  have hExp : 1≤Real.exp t := by rw [←Real.exp_zero]; exact Real.exp_le_exp.mpr ht
  have hceil : (radius B t:ℝ)≤2*Real.exp t*(B:ℝ)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hNat : ((2*radius B t+1:ℕ):ℝ)≤Real.exp t*(4*(B:ℝ)+3) := by
    push_cast
    nlinarith only [hceil,hExp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ Real.log (Real.exp t*(4*(B:ℝ)+3)) := Real.log_le_log (by positivity) hNat
    _ = _ := by rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]

end MultiplicativeConvolutions.EntropyGridGrowth
