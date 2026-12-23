import CutOverlaps.PacketGainTraceAtlas

/-! Canonical complex extensions of actual products. The
identity theorem removes any dependence on the spelling. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

namespace Atlas
variable (r : Atlas G)

def read (a : Piece G) := composeMaps r.φ a.length (path a)

omit [Fintype σ] [Nonempty σ] in
theorem line (x : unitInterval) : (x.val:ℂ) ∈ r.Ω := r.eye ⟨_,x.property,rfl⟩

theorem trace_at (a : Piece G) (x : unitInterval) :
    r.read a x = ((a.act x:ℝ):ℂ) := evaluate_path r.trace a x

omit [Fintype σ] [Nonempty σ] in
theorem inner : r.Δ ⊆ interior r.U :=
  (subset_interior_iff_isOpen.mpr r.domain.outer).trans (interior_mono r.embed)

theorem smooth (a : Piece G) : AnalyticOnNhd ℂ (r.read a) r.Δ := by
  apply DifferentiableOn.analyticOnNhd _ r.domain.outer
  intro z hz
  exact (r.system.word_diff _ _ (r.system.sub (r.embed hz))).differentiableWithinAt

theorem stable (a : Piece G) : MapsTo (r.read a) r.Δ r.Δ :=
  compose_invariant (fun i => (r.domain.letters i).maps) _ _

omit [Fintype σ] [Nonempty σ] in
theorem identical {F H : ℂ → ℂ} (hf : AnalyticOnNhd ℂ F r.Δ)
    (hh : AnalyticOnNhd ℂ H r.Δ) (both : ∀ x : unitInterval, F x = H x) : EqOn F H r.Δ := by
  have zero : (0:ℂ) ∈ r.Δ := by simpa using r.domain.sub (r.line 0)
  refine hf.eqOn_of_preconnected_of_frequently_eq hh r.domain.connected zero ?_
  have t : Tendsto (fun n => (period n:ℂ)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).comp Ball.periods_zero
    · simpa using (period_pos n).ne'
  intro avoid
  obtain ⟨n,hn⟩ := (t.eventually avoid).exists
  exact hn (both ⟨period n,(period_pos n).le,History.Jet.unit _⟩)

theorem join (a b : Piece G) {z : ℂ} (hz : z ∈ r.Δ) :
    r.read (a.join b) z = r.read a (r.read b z) := by
  refine r.identical (r.smooth _) ((r.smooth a).comp (r.smooth b) (r.stable b)) ?_ hz
  intro x
  rw [Function.comp_apply,r.trace_at,r.trace_at,r.trace_at,Piece.join_act]

end Atlas
end DistinctPressure.PacketGain.Guarding
