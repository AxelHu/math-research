import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Ring

/-! Taylor coordinates at the origin. No extension of the entire vector
space of germs to one fixed open set is needed. -/

/-! Scalar extension of #246, DirectTaylor. -/

noncomputable section

open Set Filter
open scoped Topology

namespace CutOverlaps.History.Direct

variable {𝕜 : Type*} [RCLike 𝕜]

variable {K : Set 𝕜} {f g : 𝕜 → 𝕜}

theorem jets_of_eqOn (hu : UniqueDiffOn 𝕜 K) (hz : (0 : 𝕜) ∈ K)
    (hf : AnalyticAt 𝕜 f 0) (hg : AnalyticAt 𝕜 g 0) (h : EqOn f g K) (j : ℕ) :
    iteratedDeriv j f 0 = iteratedDeriv j g 0 := by
  rw [← iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt hz,
    ← iteratedDerivWithin_eq_iteratedDeriv hu hg.contDiffAt hz]
  exact iteratedDerivWithin_congr h hz

theorem eqOn_of_jets (hc : IsPreconnected K) (hz : (0 : 𝕜) ∈ K)
    (hf : AnalyticOnNhd 𝕜 f K) (hg : AnalyticOnNhd 𝕜 g K)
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

private theorem analytic_iterated {x : 𝕜} (ha : AnalyticAt 𝕜 f x) (j : ℕ) :
    AnalyticAt 𝕜 (iteratedDeriv j f) x := by
  induction j with
  | zero => simpa using ha
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- The dilation identity requires analyticity only at the point of interest. -/
theorem iteratedDeriv_dilation (a : 𝕜) {x : 𝕜} (ha : AnalyticAt 𝕜 f (a * x)) (j : ℕ) :
    iteratedDeriv j (fun t => f (a * t)) x = a ^ j * iteratedDeriv j f (a * x) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have he : iteratedDeriv j (fun t => f (a * t)) =ᶠ[𝓝 x]
        (fun y => a ^ j * iteratedDeriv j f (a * y)) := by
      have ht : Tendsto (fun y : 𝕜 => a * y) (𝓝 x) (𝓝 (a * x)) :=
        (continuous_const.mul continuous_id).tendsto x
      exact (ht.eventually ha.eventually_analyticAt).mono fun _ hy => ih hy
    have hd : HasDerivAt (fun y : 𝕜 => a * y) a x := by
      simpa using (hasDerivAt_id' x).const_mul a
    have hd' := (((analytic_iterated ha j).differentiableAt.hasDerivAt.comp x hd).const_mul
      (a ^ j)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_succ, he.deriv_eq]
    exact hd'.trans (by ring)

end CutOverlaps.History.Direct
