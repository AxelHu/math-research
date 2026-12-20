import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring

/-! Taylor coordinates on an interval. No extension of the entire vector
space of germs to one fixed open set is needed. -/

noncomputable section

open Set Filter
open scoped Topology

namespace DistinctPressure

variable {K : Set ℝ} {f g : ℝ → ℝ}

theorem jets_of_eqOn (hu : UniqueDiffOn ℝ K) (hz : (0 : ℝ) ∈ K)
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (h : EqOn f g K) (j : ℕ) :
    iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
  rw [← iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt hz,
    ← iteratedDerivWithin_eq_iteratedDeriv hu hg.contDiffAt hz]
  exact iteratedDerivWithin_congr h hz

theorem eqOn_of_jets (hc : IsPreconnected K) (hz : (0 : ℝ) ∈ K)
    (hf : AnalyticOnNhd ℝ f K) (hg : AnalyticOnNhd ℝ g K)
    (h : ∀ j, iteratedDeriv j f 0 = iteratedDeriv j g 0) : EqOn f g K := by
  have ha := (hf 0 hz).sub (hg 0 hz)
  have he : analyticOrderAt (f - g) 0 = ⊤ := by
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr
    intro j _
    rw [iteratedDeriv_sub (hf 0 hz).contDiffAt (hg 0 hz).contDiffAt, h j, sub_self]
  apply hf.eqOn_of_preconnected_of_eventuallyEq hg hc hz
  exact (analyticOrderAt_eq_top.mp he).mono fun _ hy => sub_eq_zero.mp hy

private theorem analytic_iterated {x : ℝ} (ha : AnalyticAt ℝ f x) (j : ℕ) :
    AnalyticAt ℝ (iteratedDeriv j f) x := by
  induction j with
  | zero => simpa using ha
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- The dilation identity requires analyticity only at the point of interest. -/
theorem iteratedDeriv_dilation (a : ℝ) {x : ℝ} (ha : AnalyticAt ℝ f (a * x)) (j : ℕ) :
    iteratedDeriv j (fun t => f (a * t)) x = a ^ j * iteratedDeriv j f (a * x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have he : iteratedDeriv j (fun t => f (a * t)) =ᶠ[𝓝 x]
        (fun y => a ^ j * iteratedDeriv j f (a * y)) := by
      have ht : Tendsto (fun y : ℝ => a * y) (𝓝 x) (𝓝 (a * x)) :=
        (continuous_const.mul continuous_id).tendsto x
      exact (ht.eventually ha.eventually_analyticAt).mono fun _ hy => ih hy
    have hd : HasDerivAt (fun y : ℝ => a * y) a x := by
      simpa using (hasDerivAt_id' x).const_mul a
    have hd' := (((analytic_iterated ha j).differentiableAt.hasDerivAt.comp x hd).const_mul
      (a ^ j)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_succ, he.deriv_eq]
    exact hd'.trans (by ring)

end DistinctPressure
