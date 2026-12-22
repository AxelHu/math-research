import EntropySecondOrder.FiniteFlow

/-!
# Removing all Hermite cutoffs for a prescribed family of tests

It suffices to compare with one test at each time. The proof uses no
measurability of a minimizing selection and never interchanges two
infima with an integral.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

namespace Signal
variable {Ω : Type*} [Fintype Ω] (S : Signal Ω)

def penalty (s : ℝ) (F : Ω → H) :=
  1 - 2*S.coeff F 1 + ⟪S.mean F,S.mean F⟫ +
    exp (2*s) * (S.pair F F - ⟪S.mean F,S.mean F⟫)

def trial (s : ℝ) (F : Ω → H) (d : ℕ) :=
  1 - 2*S.coeff F 1 + exp (2*s) * S.cost d (exp (-2*s)) F

theorem trial_limit (s : ℝ) (F : Ω → H) :
    Tendsto (S.trial s F) atTop (𝓝 (S.penalty s F)) := by
  have h := ((((S.kept_limit F).const_mul (1-exp (-2*s))).const_sub
    (S.pair F F)).const_mul (exp (2*s))).const_add (1 - 2*S.coeff F 1)
  have he : exp (2*s)*exp (-2*s) = 1 := by
    rw [← exp_add,show 2*s + -2*s = 0 by ring,exp_zero]
  unfold trial cost penalty
  convert h using 2
  linarith only [congrArg (· * ⟪S.mean F,S.mean F⟫) he]

theorem error_le_trial (s t : ℝ) (d : ℕ) {F : Ω → H}
    (hF : (S.table t).Test F) :
    (S.path d).f s t ≤ S.trial s F d := by
  let r := exp (-2*s)
  have he : exp (2*s)*r = 1 := by
    unfold r
    rw [← exp_add,show 2*s + -2*s = 0 by ring,exp_zero]
  have h := (S.table t).cost_bound (exp_pos (-2*s)) (frame d).e hF
  have hc : ⟪(frame d).e,S.block d F⟫ = S.coeff F 1 := axis_inner _ _
  rw [hc] at h
  have hq := mul_le_mul_of_nonneg_left h (exp_pos (2*s)).le
  let x := (frame d).x ((S.table t).A d r)
  change exp (2*s)*(2*r*S.coeff F 1-r*x) ≤ exp (2*s) * S.cost d r F at hq
  change 1-x ≤ 1-2*S.coeff F 1 + exp (2*s)*S.cost d r F
  linarith only [hq,congrArg (· * x) he,congrArg (· * S.coeff F 1) he]

theorem trial_nonneg (s t : ℝ) {F : Ω → H}
    (hF : (S.table t).Test F) : 0 ≤ S.penalty s F :=
  ge_of_tendsto' (S.trial_limit s F) (fun d =>
    ((S.table t).contraction d |>.error_nonneg (frame d) s).trans (S.error_le_trial s t d hF))

theorem vanishing_excess (s t : ℝ) {F : Ω → H} (hF : (S.table t).Test F) :
    Tendsto (fun d => max ((S.path d).f s t - S.penalty s F) 0) atTop (𝓝 0) := by
  have h := ((S.trial_limit s F).sub_const (S.penalty s F)).max
    (tendsto_const_nhds (x := (0:ℝ)))
  rw [sub_self,max_self] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun d => le_max_right _ _)
    (fun d => max_le_max (sub_le_sub (S.error_le_trial s t d hF) le_rfl) le_rfl)

end Signal
end EntropySecondOrder
