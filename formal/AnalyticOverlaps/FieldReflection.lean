import AnalyticOverlaps.FieldAmbient
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Real branches on a symmetric disk

Reflection follows from the identity theorem, since the real data
accumulate at the origin.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric
open scoped ComplexConjugate

variable {Ω : Set ℂ} {F : ℂ → ℂ} {r : ℝ}

lemma Branch.reflection (h : Branch Ω F) (hr : 0 < r)
    (hsub : ball (0 : ℂ) r ⊆ Ω) {z : ℂ} (hz : z ∈ ball 0 r) :
    F (conj z) = conj (F z) := by
  let g := conj ∘ F ∘ conj
  have hconj {u : ℂ} (hu : u ∈ ball 0 r) : conj u ∈ ball (0 : ℂ) r := by
    simpa only [mem_ball_zero_iff, Complex.norm_conj] using hu
  have hd : DifferentiableOn ℂ g (ball 0 r) := by
    intro u hu
    exact (differentiableAt_conj_conj_iff.mpr
      (h.analytic (conj u) (hsub (hconj hu))).differentiableAt).differentiableWithinAt
  have hs : (0 : ℂ) ∈ closure ({u | F u = g u} \ {(0 : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε he
    let t := min r ε / 2
    have ht : 0 < t := by unfold t; positivity
    have htt : t < min r ε := by unfold t; linarith [lt_min hr he]
    have hv : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have hx : (t : ℂ) ∈ ball 0 r :=
      mem_ball_zero_iff.mpr (hv.trans_lt (htt.trans_le (min_le_left _ _)))
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · change F t = conj (F (conj (t : ℂ)))
      rw [Complex.conj_ofReal]
      exact (Complex.conj_eq_iff_im.mpr (h.real t (hsub hx))).symm
    · exact (norm_pos_iff.mp (hv.symm ▸ ht))
    · rw [dist_zero_left, hv]
      exact htt.trans_le (min_le_right _ _)
  have heq := (h.analytic.mono hsub).eqOn_of_preconnected_of_mem_closure
    (hd.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hr) hs
  simpa [g] using heq (hconj hz)

end AnalyticOverlaps.Field
