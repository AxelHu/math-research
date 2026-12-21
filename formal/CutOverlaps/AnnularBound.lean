import CutOverlaps.FiniteDimension
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax

/-! A three-radius inequality at radii r, 2r and 4r using
only integer powers and the maximum principle on the annulus. -/

noncomputable section
open Set Metric Filter Topology
namespace CutOverlaps.Zeros

variable {f : ℂ → ℂ} {c z : ℂ} {r M : ℝ} {n : ℕ}

def ringRegion (c : ℂ) (r : ℝ) := {w | r < dist w c ∧ dist w c < 4*r}

theorem ring_subset :
    closure (ringRegion c r) ⊆ {w | r ≤ dist w c ∧ dist w c ≤ 4*r} := by
  have cont : Continuous (fun w : ℂ => dist w c) := continuous_id.dist continuous_const
  exact closure_minimal (fun _ h => ⟨h.1.le,h.2.le⟩)
    ((isClosed_le continuous_const cont).inter (isClosed_le cont continuous_const))

theorem ring_boundary (hz : z ∈ frontier (ringRegion c r)) :
    dist z c = r ∨ dist z c = 4*r := by
  have cont : Continuous (fun w : ℂ => dist w c) := continuous_id.dist continuous_const
  have op : IsOpen (ringRegion c r) :=
    (isOpen_lt continuous_const cont).inter (isOpen_lt cont continuous_const)
  obtain ⟨lo,hi⟩ := ring_subset hz.1
  rcases lo.eq_or_lt with h|a
  · exact Or.inl h.symm
  rcases hi.eq_or_lt with h|b
  · exact Or.inr h
  exact (hz.2 (mem_interior_iff_mem_nhds.mpr (op.mem_nhds ⟨a,b⟩))).elim

theorem annular_quotient (pos : 0 < r)
    (diff : DifferentiableOn ℂ f (closedBall c (4*r)))
    (outer : ∀ w ∈ closedBall c (4*r), ‖f w‖ ≤ M)
    (inner : ∀ w ∈ closedBall c r, (4:ℝ)^n * ‖f w‖ ≤ M)
    (hz : z ∈ ringRegion c r) :
    ‖f z‖ / (dist z c)^n ≤ M / (4*r)^n := by
  let q := fun w => f w / (w-c)^n
  have probed (w : ℂ) : ‖q w‖ = ‖f w‖ / (dist w c)^n := by
    rw [dist_eq_norm]
    simp only [q,norm_div,norm_pow]
  have bounded := (isBounded_ball (x := c) (r := 4*r)).subset
    (show ringRegion c r ⊆ ball c (4*r) from fun _ h => mem_ball.mpr h.2)
  have regular : DifferentiableOn ℂ q (closure (ringRegion c r)) := by
    refine (diff.mono (fun _ hw => mem_closedBall.mpr (ring_subset hw).2)).div
      ((differentiableOn_id.sub_const _).pow _) ?_
    intro w hw
    have far := pos.trans_le (ring_subset hw).1
    exact pow_ne_zero _ (sub_ne_zero.mpr (dist_pos.mp far))
  have boundary (w) (hw : w ∈ frontier (ringRegion c r)) : ‖q w‖ ≤ M / (4*r)^n := by
    rw [probed]
    rcases ring_boundary hw with a|b
    · rw [a,mul_pow,div_le_div_iff₀ (by positivity) (by positivity)]
      have h := inner w (mem_closedBall.mpr a.le)
      rw [←mul_assoc,mul_comm ‖f w‖]
      exact mul_le_mul_of_nonneg_right h (by positivity)
    rw [b]
    exact div_le_div_of_nonneg_right (outer w (mem_closedBall.mpr b.le)) (by positivity)
  rw [←probed]
  exact Complex.norm_le_of_forall_mem_frontier_norm_le bounded regular.diffContOnCl
    boundary (subset_closure hz)

end CutOverlaps.Zeros
