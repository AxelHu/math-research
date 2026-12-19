import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! Exponential sublevel decay beats the qualifying mass uniformly in all
dimensions d≤k once α(A−2k)>βk. Multiplicative constants, including a
normalization by a tiny positive base mass, do not alter this comparison. -/
namespace MultiplicativeConvolutions.AnalyticTubeRates
open Filter Topology

theorem eventual_uniform_exclusion (k : ℕ) (A β α C D : ℝ)
    (hα : 0<α) (hβ : 0≤β) (hC : 0≤C) (hD : 0<D) (hA : β*k<α*(A-2*k)) :
    ∀ᶠ n : ℕ in atTop,∀ d : ℕ,d≤k →
      let t := D*Real.exp (-(A-2*(d:ℝ))*n)
      0<t ∧ t<1 ∧ C*t^α<Real.exp (-β*d*n) := by
  let a := A-2*(k:ℝ)
  have ha : 0<a := by
    have h₀ : 0<α*a := lt_of_le_of_lt (mul_nonneg hβ (Nat.cast_nonneg _)) hA
    exact pos_of_mul_pos_right h₀ hα.le
  have hgap : 0<α*a-β*k := sub_pos.mpr hA
  have expdecay (b : ℝ) (hb : 0<b) :
      Tendsto (fun n : ℕ=>Real.exp (-b*n)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hb))
    simpa only [neg_mul] using h
  have hdec := ((expdecay a ha).const_mul D).eventually_lt_const (show D*0<(1:ℝ) by simp)
  have hsmall := ((expdecay (α*a-β*k) hgap).const_mul (C*D^α)).eventually_lt_const (show (C*D^α)*0<(1:ℝ) by simp)
  filter_upwards [hdec,hsmall] with n hn hns
  intro d hd
  have hn₀ : (0:ℝ)≤n := Nat.cast_nonneg _
  have hdk : (d:ℝ)≤k := by exact_mod_cast hd
  have hcmp : Real.exp (-(A-2*(d:ℝ))*n)≤Real.exp (-a*n) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by dsimp [a];linarith only [hdk]) hn₀)
  have hc : D*Real.exp (-(A-2*(d:ℝ))*n)≤D*Real.exp (-a*n) := mul_le_mul_of_nonneg_left hcmp hD.le
  refine ⟨mul_pos hD (Real.exp_pos _),hc.trans_lt hn,?_⟩
  have hh : C*(D*Real.exp (-a*n))^α < Real.exp (-β*k*n) := by
    have hpos := Real.exp_pos (-β*k*n)
    have h := mul_lt_mul_of_pos_right hns hpos
    simp only [one_mul] at h
    have eq : C*(D*Real.exp (-a*n))^α=(C*D^α*Real.exp (-(α*a-β*k)*n))*Real.exp (-β*k*n) := by
      rw [Real.mul_rpow hD.le (Real.exp_pos _).le,←Real.exp_mul]
      rw [mul_assoc (C*D^α),←Real.exp_add,←mul_assoc]
      congr 2;ring
    rwa [eq]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hD.le (Real.exp_pos _).le) hc hα.le) hC).trans_lt
    (hh.trans_le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left hdk hβ]) hn₀)))

end MultiplicativeConvolutions.AnalyticTubeRates
