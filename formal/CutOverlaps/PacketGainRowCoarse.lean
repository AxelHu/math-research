import CutOverlaps.PacketGainRowMaps

/-! An independent terminal report replaces the representative
product argument. Matching the coarse preamble, the extra packets
and one tail cell leaves at most three possible coarse readings,
with no assumption on the mass near their boundaries. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Line

variable {K : Set unitInterval} (q : Source K)

namespace Source
open Components TestGeometry
variable {k l : ℕ} {F : Cells (Path q.A)} {ρ : ℝ}

theorem with_extra (uniform : q.Uniform F k ρ) :
    q.Uniform (F.pair (q.later k l)) (k+l) ρ := by
  intro x y h z hz
  have ext : block 0 l (shift k y) = block 0 l (shift k x) := h.2
  rw [compose_add,compose_add,maps_agree q.f l ext,Function.comp_apply,Function.comp_apply]
  exact uniform _ _ h.1 _ (compose_invariant q.sys.forward _ _ hz)

theorem terminal (uniform : q.Uniform F k ρ) (l : ℕ) (w : ℝ)
    (small : ρ ≤ period (depth w+1)) :
    entropy q.paths univ (q.gate w) ((F.pair (q.later k l)).pair
      (Grid.moved (location q.model (depth w+1)) (k+l))) ≤ three := by
  refine fixed_bill q.paths (q.gate_at w) ?_
  intro x y h
  have last : shift (k+l:ℕ) y ∈ (location q.model (depth w+1)).atPoint (shift (k+l:ℕ) x) := h.2
  have near : dist (q.output (shift (k+l:ℕ) x)) (q.output (shift (k+l:ℕ) y)) ≤
      period (depth w+1) := by
    rw [Real.dist_eq]
    exact Phase.close ((location_at q.model _ _ _).mp last).symm
  have left := q.weak (k+l) x (q.output_in (shift (k+l:ℕ) x))
    (q.output_in (shift (k+l:ℕ) y))
  have right := q.with_extra (l := l) uniform x y h.1 _ (q.output_in (shift (k+l:ℕ) y))
  rw [← Real.dist_eq,q.unroll (k+l) x,q.unroll (k+l) y,Phase.finer (depth w),two_mul]
  exact (dist_triangle _ _ _).trans (add_le_add (left.trans near) (right.trans small))

theorem gate_future (t : ℝ) : Ahead (q.gate t) := by
  intro x y eq
  have same := q.model.observation.reads_future q.model.observation.on_core x y eq
  change (seen q.model).value y ∈ (q.translated (depth t)).atPoint ((seen q.model).value x)
  rw [show (seen q.model).value x = (seen q.model).value y from same]
  exact (q.translated _).mem _

end Source
end DistinctPressure.PacketGain
