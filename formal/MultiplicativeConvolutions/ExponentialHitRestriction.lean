import MultiplicativeConvolutions.FiniteHitLIntegral

/-! An exponential moment restricted to a ball bounds the retained
mass of that ball after deleting small cumulative surprisal. -/
noncomputable section
namespace MultiplicativeConvolutions.ExponentialHitRestriction

open Set MeasureTheory
open scoped Classical ENNReal

variable {X : Type*} [MeasurableSpace X] (Q : Measure X)

theorem exp_hit_restriction (f : X→ℝ) (A : Set X) (hf : Measurable f) (hA : MeasurableSet A)
    (K N : ℕ) (hK : 0<K) (u : ℝ)
    (hMoment : (∫⁻ x,if x∈A then ENNReal.ofReal (Real.exp (f x)) else 0 ∂Q)≤((K:ℕ):ℝ≥0∞)^N) :
    Q (A∩{x | u+(N:ℝ)*Real.log K≤f x})≤ENNReal.ofReal (Real.exp (-u)) := by
  let T := u+(N:ℝ)*Real.log K
  let E := A∩{x | T≤f x}
  have hE : MeasurableSet E := hA.inter (measurableSet_le measurable_const hf)
  let a := ENNReal.ofReal (Real.exp (-T))
  let F (x : X) := if x∈A then ENNReal.ofReal (Real.exp (f x)) else 0
  have hF : Measurable F := Measurable.ite hA
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hf)) measurable_const
  have hDom (x : X) : E.indicator (fun _=> (1:ℝ≥0∞)) x≤a*F x := by
    by_cases hx : x∈E
    · have h₀ : x∈A := hx.1
      have h₁ : T≤f x := hx.2
      unfold F a
      rw [indicator_of_mem hx,if_pos h₀,←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add,
        ←ENNReal.ofReal_one,←Real.exp_zero]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith only [h₁]))
    · rw [indicator_of_notMem hx]
      exact zero_le _
  have hB := lintegral_mono (μ:=Q) hDom
  rw [lintegral_indicator_const hE,one_mul,lintegral_const_mul a hF] at hB
  have hFinal : a*((K:ℕ):ℝ≥0∞)^N=ENNReal.ofReal (Real.exp (-u)) := by
    have hR : 0<(K:ℝ) := by exact_mod_cast hK
    have hEq : ((K:ℕ):ℝ≥0∞)^N=ENNReal.ofReal ((K:ℝ)^N) := by
      rw [ENNReal.ofReal_pow hR.le,ENNReal.ofReal_natCast]
    rw [hEq,←Real.exp_log hR,←Real.exp_nat_mul]
    unfold a
    rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
    congr 2
    unfold T
    ring
  exact hB.trans ((mul_le_mul_right hMoment a).trans_eq hFinal)

end MultiplicativeConvolutions.ExponentialHitRestriction
