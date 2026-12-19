import PeakFlat.CompletedTraceGauge
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! Pathwise localization of the phase gauge: exact finite telescoping,
followed by the actual limit of finite phases. No uniform main-phase
bound or Markov product packing is postulated by this theorem. -/
noncomputable section
namespace PeakFlat.PathPhaseTelescoping
open Finset Filter Topology PeakFlat.PhaseIntegerDistance

theorem prod_gauge_telescopes (a v : ℕ→ℂ) (hv : ∀ n,v n≠0) (N : ℕ) :
    (∏ j∈range N,a j*v (j+1)/v j)=(∏ j∈range N,a j)*v N/v 0 := by
  induction N with
  | zero => simp [hv]
  | succ n ih =>
      rw [prod_range_succ,prod_range_succ,ih]
      field_simp [hv]

theorem phase_sum_range (x : ℕ→ℝ) (N : ℕ) :
    phase (∑ i∈range N,x i)=∏ i∈range N,phase (x i) := by
  induction N with
  | zero => simp [phase]
  | succ n ih =>
      rw [sum_range_succ,prod_range_succ,←ih]
      simp only [phase,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem localized_phase_limit (x : ℕ→ℝ) (v : ℕ→ℂ) (X : ℝ)
    (hv : ∀ n,v n≠0) (hV : ∀ᶠ n in atTop,v n=1)
    (hX : Tendsto (fun N=>∑ j∈range N,x j) atTop (𝓝 X)) :
    Tendsto (fun N=>∏ j∈range N,phase (x j)*v (j+1)/v j)
      atTop (𝓝 (phase X/v 0)) := by
  have hC : Continuous phase := by unfold phase; fun_prop
  have H := ((hC.tendsto X).comp hX).div_const (v 0)
  apply Tendsto.congr' ?_ H
  filter_upwards [hV] with n hn
  simp only [Function.comp_apply]
  rw [prod_gauge_telescopes _ _ hv,hn,mul_one,phase_sum_range]

#print axioms localized_phase_limit
end PeakFlat.PathPhaseTelescoping
