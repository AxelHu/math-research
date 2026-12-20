import AnalyticOverlaps.FieldChartDichotomy
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-!
# Extending real interval data to a symmetric domain

The source interval need not contain the origin. Real preservation
on this closed interval, including both endpoints, suffices.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function
open scoped ComplexConjugate

def realInterval (l r : ℝ) : Set ℂ := Complex.ofReal '' Icc l r

variable {l r δ : ℝ} {F : ℂ → ℂ}

namespace realInterval

lemma compact (l r : ℝ) : IsCompact (realInterval l r) :=
  isCompact_Icc.image Complex.continuous_ofReal

lemma convex (l r : ℝ) : Convex ℝ (realInterval l r) :=
  (convex_Icc l r).linear_image Complex.ofRealLI.toLinearMap

lemma real {z : ℂ} (hz : z ∈ realInterval l r) : z.im = 0 := by
  obtain ⟨x, _, rfl⟩ := hz
  exact Complex.ofReal_im x

lemma ofReal_mem {x : ℝ} (hx : x ∈ Icc l r) : (x : ℂ) ∈ realInterval l r :=
  mem_image_of_mem _ hx

lemma symmetric (l r δ : ℝ) : MapsTo conj (thickening δ (realInterval l r))
    (thickening δ (realInterval l r)) := by
  intro z hz
  obtain ⟨w, hw, hd⟩ := mem_thickening_iff.mp hz
  have he := Complex.conj_eq_iff_im.mpr (real hw)
  exact mem_thickening_iff.mpr ⟨conj w, he.symm ▸ hw, by rwa [Complex.dist_conj_conj]⟩

lemma analytic_tube (ha : AnalyticOnNhd ℂ F (realInterval l r)) :
    ∃ δ > 0, AnalyticOnNhd ℂ F (thickening δ (realInterval l r)) := by
  have ho : IsOpen {z | AnalyticAt ℂ F z} :=
    isOpen_iff_mem_nhds.mpr fun _ h => AnalyticAt.eventually_analyticAt h
  obtain ⟨s, hs, hsub⟩ := (compact l r).exists_thickening_subset_open ho (fun _ hz => ha _ hz)
  exact ⟨s, hs, fun _ hz => hsub hz⟩

lemma real_tube (hlr : l < r) (hd : 0 < δ)
    (ha : AnalyticOnNhd ℂ F (thickening δ (realInterval l r)))
    (hm : MapsTo F (realInterval l r) (realInterval l r)) :
    RealOn (thickening δ (realInterval l r)) F := by
  let g := conj ∘ F ∘ conj
  have hg : DifferentiableOn ℂ g (thickening δ (realInterval l r)) := by
    intro x hx
    exact (differentiableAt_conj_conj_iff.mpr
      (ha _ (symmetric l r δ hx)).differentiableAt).differentiableWithinAt
  have hs : (l : ℂ) ∈ closure ({u | F u = g u} \ {(l : ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε he
    let t := min (r - l) ε / 2
    have ht : 0 < t := by unfold t; have := sub_pos.mpr hlr; positivity
    have htt : t < min (r - l) ε := by unfold t; linarith [lt_min (sub_pos.mpr hlr) he]
    have hv : dist ((l + t : ℝ) : ℂ) l = t := by
      rw [dist_eq_norm, Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ht]
    have hx : l + t ∈ Icc l r :=
      ⟨by linarith, by linarith [htt.trans_le (min_le_left _ _)]⟩
    refine ⟨(l + t : ℝ), ⟨?_, ?_⟩, ?_⟩
    · change F _ = conj (F (conj ((l + t : ℝ) : ℂ)))
      rw [Complex.conj_ofReal]
      exact (Complex.conj_eq_iff_im.mpr (real (hm (ofReal_mem hx)))).symm
    · exact dist_pos.mp (hv.symm ▸ ht)
    · rw [dist_comm, hv]
      exact htt.trans_le (min_le_right _ _)
  have hl := self_subset_thickening hd _ (ofReal_mem (left_mem_Icc.mpr hlr.le))
  have he := ha.eqOn_of_preconnected_of_mem_closure (hg.analyticOnNhd isOpen_thickening)
    ((convex l r).thickening δ).isPreconnected hl hs
  intro x hx
  exact Complex.conj_eq_iff_im.mp (by simpa [g] using (he hx).symm)

end realInterval
end AnalyticOverlaps.Field
