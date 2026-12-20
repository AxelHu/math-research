import TwoLines.Contraction
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Conformality and global derivative regularity

At every point of the closed square the selected branch is analytic on
a neighbourhood. The real differential acts by complex multiplication
and has a Lipschitz bound on the entire square.
-/

namespace TwoLines

noncomputable section

open scoped NNReal

theorem H_analyticAt (z : ℂ) : AnalyticAt ℂ H z := by
  have h : AnalyticAt ℂ (fun x : ℂ => 2*x) z :=
    (analyticAt_const (v := (2 : ℂ))).mul analyticAt_id
  exact (analyticAt_const (v := -Complex.I)).mul h.cexp

variable {N : ℕ}

theorem T_analyticAt (i : Letter N) {w : ℂ} (hw : ‖w‖ ≤ 8) :
    AnalyticAt ℂ (T i) w := by
  have h : AnalyticAt ℂ (denom i) w :=
    (analyticAt_const (v := (1 : ℂ))).sub
      ((analyticAt_const (v := (coeff i : ℂ))).mul analyticAt_id)
  have he : AnalyticAt ℂ (fun v : ℂ => (eps N : ℂ) * v) w :=
    (analyticAt_const (v := (eps N : ℂ))).mul analyticAt_id
  exact (analyticAt_const (v := (p i : ℂ))).add (he.div h (denom_ne_zero i hw))

variable [NeZero N]

theorem f_analyticAt (i : Letter N) {z : ℂ} (hz : z ∈ box) : AnalyticAt ℂ (f i) z := by
  have hv : AnalyticAt ℂ (value i) z :=
    (analyticAt_const (v := (sign i : ℂ))).mul
      ((T_analyticAt i (H_norm_box hz).le).comp (H_analyticAt z))
  exact (analyticAt_const (v := (height i : ℂ) * Complex.I)).add
    ((hv.clog (value_mem_slitPlane i hz)).div_const (c := (2 : ℂ)))

theorem f_conformalAt (i : Letter N) {z : ℂ} (hz : z ∈ box) : ConformalAt (f i) z := by
  apply (f_hasDerivAt i hz).differentiableAt.conformalAt
  rw [(f_hasDerivAt i hz).deriv]
  exact df_ne_zero i hz

set_option backward.isDefEq.respectTransparency false in
theorem f_fderiv_real (i : Letter N) {z : ℂ} (hz : z ∈ box) (v : ℂ) :
    fderiv ℝ (f i) z v = v * df i z := by
  rw [((f_hasDerivAt i hz).hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem f_norm_fderiv_real (i : Letter N) {z : ℂ} (hz : z ∈ box) :
    ‖fderiv ℝ (f i) z‖ = ‖df i z‖ := by
  rw [((f_hasDerivAt i hz).hasFDerivAt.restrictScalars ℝ).fderiv,
      ContinuousLinearMap.norm_restrictScalars, ContinuousLinearMap.norm_toSpanSingleton]

theorem f_real_contraction (i : Letter N) {z : ℂ} (hz : z ∈ box) :
    0 < ‖fderiv ℝ (f i) z‖ ∧ ‖fderiv ℝ (f i) z‖ < 1/20 := by
  rw [f_norm_fderiv_real i hz]
  exact ⟨norm_pos_iff.mpr (df_ne_zero i hz),
    (df_norm_le i hz).trans_lt (contraction_bound N)⟩

set_option backward.isDefEq.respectTransparency false in
theorem f_contDiffOn (i : Letter N) {n} : ContDiffOn ℝ n (f i) box :=
  fun _ hz => ((f_analyticAt i hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt

set_option backward.isDefEq.respectTransparency false in
theorem f_fderiv_lipschitz (i : Letter N) :
    ∃ C : ℝ≥0, LipschitzOnWith C (fderiv ℝ (f i)) box := by
  have h : ContDiffOn ℝ 1 (fderiv ℝ (f i)) box := by
    intro z hz
    have ha : ContDiffAt ℝ (1+1) (f i) z :=
      (f_analyticAt i hz).contDiffAt.restrict_scalars ℝ
    exact (ha.fderiv_right le_rfl).contDiffWithinAt
  exact h.exists_lipschitzOnWith one_ne_zero convex_box isCompact_box

end
end TwoLines
