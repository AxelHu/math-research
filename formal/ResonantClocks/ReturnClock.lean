import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The entropy-rate passage from a return clock to the original
edge clock. The model-specific coding and square-root discrepancy
bounds are explicit inputs to this limit theorem. -/
noncomputable section
namespace ResonantClocks.ReturnClock

open Filter Set
open scoped Topology

theorem sqrt_error_over_count (C : ℝ) :
    Tendsto (fun n : ℕ => C*(Real.sqrt (n:ℝ)+1)/(n:ℝ)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hS : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  have hb : Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    apply hS.congr'
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (0:ℝ)<n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hne := (Real.sqrt_pos.2 hn').ne'
    field_simp [hn'.ne',hne]
    rw [Real.sq_sqrt hn'.le]
  have h1 : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp hN
  simpa only [mul_div_assoc,add_div,zero_add,mul_zero] using (hb.add h1).const_mul C

/-- Subadditivity supplies the return-label entropy rate. A square-root
coding discrepancy at ordinary times does not change that rate; the
same error in cumulated durations gives the mean-duration denominator. -/
theorem return_clock_rate (H E T : ℕ → ℝ) (blocks : ℕ → ℕ)
    (hSub : Subadditive H) (hNonneg : ∀ m, 0≤H m)
    (hb : Tendsto blocks atTop atTop) {χ C : ℝ} (hχ : 0<χ)
    (he : ∀ n, |E n-H (blocks n)| ≤ C*(Real.sqrt (blocks n:ℝ)+1))
    (ht : ∀ n, |T n-χ*(blocks n:ℝ)| ≤ C*(Real.sqrt (blocks n:ℝ)+1)) :
    Tendsto (fun n => E n/T n) atTop (𝓝 (hSub.lim/χ)) := by
  have hMean (F G : ℕ → ℝ) (hFG : ∀ n, |F n-G n| ≤ C*(Real.sqrt (blocks n:ℝ)+1)) :
      Tendsto (fun n => (F n-G n)/(blocks n:ℝ)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_
      ((sqrt_error_over_count C).comp hb)
    exact Eventually.of_forall fun n => by
      rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ (blocks n:ℝ) from Nat.cast_nonneg _)]
      exact div_le_div_of_nonneg_right (hFG n) (Nat.cast_nonneg _)
  have hbd : BddBelow (range fun m => H m/(m:ℝ)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨m,rfl⟩
    exact div_nonneg (hNonneg m) (Nat.cast_nonneg _)
  have hH := (hSub.tendsto_lim hbd).comp hb
  have hE : Tendsto (fun n => E n/(blocks n:ℝ)) atTop (𝓝 hSub.lim) := by
    simpa only [Function.comp_apply,←add_div,sub_add_cancel,zero_add] using
      (hMean E (H ∘ blocks) he).add hH
  have hTime : Tendsto (fun n => (χ*(blocks n:ℝ))/(blocks n:ℝ)) atTop (𝓝 χ) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [(hb.eventually (eventually_ne_atTop 0))] with n hn
    exact (mul_div_cancel_right₀ χ (by exact_mod_cast hn)).symm
  have hT : Tendsto (fun n => T n/(blocks n:ℝ)) atTop (𝓝 χ) := by
    simpa only [←add_div,sub_add_cancel,zero_add] using
      (hMean T (fun n => χ*(blocks n:ℝ)) ht).add hTime
  apply (hE.div hT hχ.ne').congr'
  filter_upwards [hb.eventually (eventually_ne_atTop 0)] with n hn
  exact div_div_div_cancel_right₀ (by exact_mod_cast hn) _ _

end ResonantClocks.ReturnClock
