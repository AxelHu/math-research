import TwoLines.Regularity
import TwoLines.System
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# One common neighbourhood for all closed-square extensions

Finiteness first gives simultaneous local control. On a convex
thickening, unique continuation extends the chart identity. The
exponential strip and the fractional-linear estimate then give
injectivity throughout that neighbourhood.
-/

namespace TwoLines

noncomputable section

open Set Filter Topology Metric
open scoped NNReal

private def good (N : ℕ) := {z : ℂ |
  ‖H z‖ < 8 ∧ |(2*z).im| < Real.pi ∧
    ∀ i : Letter N, AnalyticAt ℂ (f i) z ∧ f i z ∈ U ∧
      deriv (f i) z ≠ 0 ∧ ‖deriv (f i) z‖ < 1/20}

variable (N : ℕ) [NeZero N]

private theorem good_interior : box ⊆ interior (good N) := by
  intro z hz
  apply mem_interior_iff_mem_nhds.mpr
  have h₁ := H_continuous.norm.continuousAt.eventually_lt continuousAt_const (H_norm_box hz)
  have h₂ : |(2*z).im| < Real.pi := by
    rw [two_mul, Complex.add_im, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hz.2, Real.pi_gt_three]
  have hm : Continuous (fun x : ℂ => |(2*x).im|) :=
    (Complex.continuous_im.comp (continuous_const.mul continuous_id)).abs
  have h₃ := hm.continuousAt.eventually_lt continuousAt_const h₂
  apply h₁.and
  apply h₃.and
  apply eventually_all.mpr
  intro i
  have ha := f_analyticAt i hz
  have hh := ha.deriv.continuousAt
  have hne : deriv (f i) z ≠ 0 := (f_hasDerivAt i hz).deriv ▸ df_ne_zero i hz
  have hb : ‖deriv (f i) z‖ < 1/20 := by
    rw [(f_hasDerivAt i hz).deriv]
    exact (df_norm_le i hz).trans_lt (contraction_bound N)
  exact ha.eventually_analyticAt.and
    ((ha.continuousAt.eventually (isOpen_U.mem_nhds (f_mem_U i hz))).and
      ((hh.eventually_ne hne).and (hh.norm.eventually_lt continuousAt_const hb)))

set_option backward.isDefEq.respectTransparency false in
private theorem chart_extended {V : Set ℂ} (hv : Convex ℝ V) (hb : box ⊆ V)
    (hg : V ⊆ good N) (i : Letter N) : Set.EqOn (H ∘ f i) (T i ∘ H) V := by
  have hl : AnalyticOnNhd ℂ (H ∘ f i) V :=
    fun _ hz => (H_analyticAt _).comp ((hg hz).2.2 i).1
  have hr : AnalyticOnNhd ℂ (T i ∘ H) V :=
    fun _ hz => (T_analyticAt i (hg hz).1.le).comp (H_analyticAt _)
  apply hl.eqOn_of_preconnected_of_eventuallyEq hr hv.isPreconnected
    (hb (U_subset_box zero_mem_U))
  filter_upwards [isOpen_U.mem_nhds zero_mem_U] with z hz
  exact H_f i (U_subset_box hz)

omit [NeZero N] in
private theorem chart_inj_extended {V : Set ℂ} (hg : V ⊆ good N) :
    Set.InjOn H V := by
  intro x hx y hy h
  obtain ⟨hx₁, hx₂⟩ := abs_lt.mp (hg hx).2.1
  obtain ⟨hy₁, hy₂⟩ := abs_lt.mp (hg hy).2.1
  have he := mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) h
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    (Complex.exp_inj_of_neg_pi_lt_of_le_pi hx₁ hx₂.le hy₁ hy₂.le he)

set_option backward.isDefEq.respectTransparency false in
theorem common_extension :
    ∃ V : Set ℂ, IsOpen V ∧ Convex ℝ V ∧ Bornology.IsBounded V ∧ box ⊆ V ∧
      ∀ i : Letter N, AnalyticOnNhd ℂ (f i) V ∧ Set.MapsTo (f i) V U ∧
        Set.InjOn (f i) V ∧ (∀ z ∈ V, ConformalAt (f i) z) ∧
        LipschitzOnWith (1/20 : ℝ≥0) (f i) V := by
  obtain ⟨δ, hd, hv⟩ := isCompact_box.exists_thickening_subset_open isOpen_interior
    (good_interior N)
  have hg : thickening δ box ⊆ good N := hv.trans interior_subset
  have hc := convex_box.thickening δ
  have hb := self_subset_thickening hd box
  refine ⟨thickening δ box, isOpen_thickening, hc, isCompact_box.isBounded.thickening,
    hb, ?_⟩
  intro i
  have ht := chart_extended N hc hb hg i
  refine ⟨fun _ hz => ((hg hz).2.2 i).1, fun _ hz => ((hg hz).2.2 i).2.1,
    ?_, ?_, ?_⟩
  · intro x hx y hy h
    apply chart_inj_extended N hg hx hy
    exact T_inj i (hg hx).1.le (hg hy).1.le
      ((ht hx).symm.trans ((congrArg H h).trans (ht hy)))
  · intro z hz
    have h := (hg hz).2.2 i
    exact h.1.differentiableAt.conformalAt h.2.2.1
  · apply hc.lipschitzOnWith_of_nnnorm_deriv_le
      (fun _ hz => ((hg hz).2.2 i).1.differentiableAt)
    intro z hz
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact ((hg hz).2.2 i).2.2.2.le

end
end TwoLines
