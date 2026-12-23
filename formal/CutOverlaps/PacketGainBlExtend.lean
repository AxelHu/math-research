import CutOverlaps.PacketGainBlProject
import CutOverlaps.PacketGainFreshWord
import CutOverlaps.LineLinearizer
import CutOverlaps.HistoryMarkerSupport

/-! One common invariant complex tube for every product,
including words with different spellings and coincident actions. -/

noncomputable section
open Set Metric CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Localization
open Components Pressure Pressure.Interval AnalyticOverlaps.Field

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {r ε : ℝ} {k : ℕ}

def domain (t : ℝ) := thickening t (realInterval 0 1)

structure Extend (G : Generators σ) (r : ℝ) where
  F : σ → ℂ → ℂ
  pos : 0 < r
  small : 32*r ≤ 1
  trace : Lift.Trace G.map F Line.segment
  acts : ∀ i, TubeBranch (domain (32*r)) (F i)

theorem extend (an : ∀ i, AnalyticOnNhd ℝ (G.map i) Line.segment) :
    ∃ r : ℝ, Nonempty (Extend G r) := by
  have sys := History.Markers.interval G an
  obtain ⟨F,tr⟩ := Lift.trace sys.analytic
  have branch (i : σ) : IntervalBranch 0 1 (F i) :=
    ⟨tr.hol i,tr.forward sys.forward i,fun z hz => (tr.derivative sys.slope i z hz).1,
      fun z hz => (tr.derivative sys.slope i z hz).2⟩
  obtain ⟨s,hs,good⟩ := common_tubes (Classical.arbitrary σ) branch zero_lt_one
  let r := min s 1/32
  have pos : 0 < r := by unfold r; positivity
  have eq : 32*r = min s 1 := by unfold r; ring
  exact ⟨r,⟨F,pos,eq.le.trans (min_le_right _ _),tr,
    good _ (by positivity) (eq.le.trans (min_le_left _ _))⟩⟩

namespace Extend

variable (E : Extend G r)

omit [Fintype σ] [Nonempty σ] in
theorem compose (n : ℕ) (w : Path σ) :
    DifferentiableOn ℂ (composeMaps E.F n w) (domain (32*r)) ∧
      MapsTo (composeMaps E.F n w) (domain (32*r)) (domain (32*r)) ∧
      ∀ x ∈ Line.segment, composeMaps E.F n w (x:ℂ) = Complex.ofReal (composeMaps G.map n w x) := by
  induction n with
  | zero => exact ⟨differentiableOn_id,mapsTo_id _,fun _ _ => rfl⟩
  | succ n ih =>
    have h := E.acts (w n)
    refine ⟨ih.1.comp (fun z hz => (h.analytic z hz).differentiableAt.differentiableWithinAt)
      h.maps,ih.2.1.comp h.maps,?_⟩
    intro x hx
    rw [composeMaps,Function.comp_apply,E.trace.eq _ _ hx,ih.2.2 _ (G.mapsTo _ hx)]
    rfl

omit [Fintype σ] [Nonempty σ] in
include E in
theorem size {z : ℂ} (hz : z ∈ domain (32*r)) : ‖z‖ ≤ 2 := by
  obtain ⟨_,⟨x,hx,rfl⟩,near⟩ := mem_thickening_iff.mp hz
  have small : ‖(x:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2
  rw [dist_eq_norm] at near
  exact (norm_le_norm_sub_add z (x:ℂ)).trans (by linarith only [near,small,E.small])

end Extend
end DistinctPressure.PacketGain.Localization
