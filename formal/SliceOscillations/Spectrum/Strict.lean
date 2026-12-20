import SliceOscillations.Spectrum.Residual

/-! Even a non-orbit angular shift cannot produce the exact
negative of the centered length. This sharpens the lower endpoint
of the covariance interval. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Spectrum.Strict

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Distribution.Angles Distribution.Correlation

theorem no_flip (z : Torus) :
    ¬ (∀ᵐ x : Torus, centered x = -centered (x+z)) := by
  intro h
  let a := Angles.value id + Angles.value id
  have e : (fun x => phase x + phase (x+z)) =ᵐ[volume] fun _ => a := by
    filter_upwards [h] with x hx
    rw [centered,centered] at hx
    change phase x + phase (x+z) = Angles.value id + Angles.value id
    linarith
  have v : Residual.Vanishes (fun x => phase x + phase (x+z)) := by
    filter_upwards [Residual.zero,Residual.shift Residual.zero z] with x p q
    simpa only [add_zero] using p.add q
  have eq := Residual.unique v e continuous_const
  exact (add_pos Statistics.pos Statistics.pos).ne' (congrFun eq 0)

theorem sum_ne (z : Torus) : vector + moved z ≠ 0 := by
  intro eq
  apply no_flip z
  have f : vector =ᵐ[volume] centered := Correlation.square.coeFn_toLp
  have g : vector = -moved z := eq_neg_of_add_eq_zero_left eq
  rw [g] at f
  filter_upwards [f,Lp.coeFn_neg (moved z),Rigidity.moved_ae z] with x a b c
  exact a.symm.trans (b.trans (congrArg Neg.neg c))

theorem lower (z : Torus) : -cov 0 < cov z := by
  rw [Correlation.inner,Correlation.inner,Rigidity.moved_zero,real_inner_self_eq_norm_sq,
    ← neg_div]
  apply (div_lt_div_iff_of_pos_right measureReal_univ_pos).mpr
  have u := sq_pos_of_pos (norm_pos_iff.mpr (sum_ne z))
  rw [norm_add_sq_real,Rigidity.norm_moved] at u
  linarith

theorem interval : ∃ b : ℝ, -cov 0 < b ∧ b < 0 ∧
    closure (range Syndetic.lag) = Icc b (cov 0) ∧
    LagLaw.prob.support = Icc b (cov 0) := by
  obtain ⟨b,_,h,e⟩ := LagRange.interval
  have m : b ∈ range cov := by
    rw [e]
    exact left_mem_Icc.mpr (h.trans Correlation.positive).le
  obtain ⟨x,rfl⟩ := m
  exact ⟨cov x,lower x,h,LagRange.closure_lag.trans e,LagLaw.support.trans e⟩

end SliceOscillations.Spectrum.Strict
