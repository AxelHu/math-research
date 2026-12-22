import CutOverlaps.GrowthBound
import AnalyticOverlaps.FieldInterval
import AnalyticOverlaps.FieldMetric

/-! A change of coordinates on a compact enlargement. No contraction
or regular system in the new coordinate is assumed. -/

noncomputable section
open Set Metric Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Growth.Charted
open AnalyticOverlaps.Field Components Geometric

variable {A : Type*} {g : A → ℂ → ℂ} {I J Ω : Set ℂ} {H : ℂ → ℂ}
    (r : RegularSystem g I J) (h : Coordinate Ω H) (sub : J ⊆ Ω)

include r h sub

theorem words (n : ℕ) (w : Path A) {x : ℂ} (hx : x ∈ J) :
    composeMaps (fun a => rechart Ω H (g a)) n w (H x) =
      H (composeMaps g n w x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [composeMaps,composeMaps,Function.comp_apply,Function.comp_apply,
      h.rechart_at _ (sub hx)]
    exact ih (r.sub (r.forward _ hx))

theorem metric (live : I.Nonempty) :
    ∃ k : ℕ, ∀ x ∈ J, ∀ y ∈ J,
      dist (H x) (H y) ≤ (2:ℝ)^k * dist x y ∧
      dist x y ≤ (2:ℝ)^k * dist (H x) (H y) := by
  have smooth := h.analytic.mono sub
  obtain ⟨C,_,upper⟩ := compact_upper r.compact smooth
  obtain ⟨D,pos,lower⟩ := compact_lower r.compact (live.mono r.sub) smooth
    (h.injective.mono sub) (fun x hx => h.regular x (sub hx))
  obtain ⟨k,big⟩ := pow_unbounded_of_one_lt (max C D⁻¹) (by norm_num : (1:ℝ) < 2)
  obtain ⟨up,down⟩ := max_le_iff.mp big.le
  refine ⟨k,fun x hx y hy => ?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  refine ⟨(upper y hy x hx).trans (mul_le_mul_of_nonneg_right up (norm_nonneg _)),?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right down (norm_nonneg _))
  rw [le_inv_mul_iff₀ pos]
  exact lower x hx y hy

theorem disk [Nonempty A] (live : I.Nonempty) :
    ∃ (c : ℂ) (R : ℝ) (k : ℕ), 0 < R ∧ ball c R ⊆ H '' I ∧
      ∀ z ∈ J, 1 + 2 * dist (H z) c / R ≤ (2:ℝ)^k := by
  obtain ⟨x,L,_,pos,inside,_⟩ := Growth.disk r live
  have hx := inside (mem_ball_self pos)
  have op := h.image_open ((inside.trans r.sub).trans sub) isOpen_ball
  obtain ⟨R,pr,hit⟩ :=
    Metric.mem_nhds_iff.mp (op.mem_nhds (mem_image_of_mem H (mem_ball_self pos)))
  have compact := r.compact.image_of_continuousOn (h.image_continuous sub)
  obtain ⟨k,high⟩ := pow_unbounded_of_one_lt (1+2*diam (H '' J)/R)
    (by norm_num : (1:ℝ) < 2)
  refine ⟨H x,R,k,pr,hit.trans (image_mono inside),?_⟩
  intro z hz
  have close := dist_le_diam_of_mem compact.isBounded (mem_image_of_mem H hz)
    (mem_image_of_mem H (r.sub hx))
  exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left close (by norm_num : (0:ℝ) ≤ 2)) pr.le)) high.le

end CutOverlaps.Growth.Charted
