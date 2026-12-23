import CutOverlaps.PacketGainFreshSpan
import CutOverlaps.PacketGainFreshAgree

/-! Every actual candidate in a front component has a common
bound in the uniform distance. Its lower length bound is
independent of the gate and the old row. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Phase Probe Decision
namespace Stage

variable {I Y : Type} {s t j : ℕ} (d : Piece G) (marks : Fin s → Piece G)
    (L : I → Piece G) (H : Y → Piece G) (e : Shown s t j I Y)
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)


theorem candidate_near {u v : Scale.Support G.family.system n}
    (same : front G analytic d.value n c u = front G analytic d.value n c v)
    (z : unitInterval) :
    dist ((candidate d marks L H e u).act z) ((candidate d marks L H e v).act z) ≤
      period (c*n) := by
  letI := targetMetric G analytic d.value n
  have pos : 0 < (G.family.system.letters.card:ℝ)^n :=
    pow_pos (Nat.cast_pos.mpr G.family.system.nonempty.card_pos) _
  have near := coarse_diameter (n := n) (c := c) (x := u) (y := v) pos
    (Scale.support_card G.family.system n) same
  exact (uniform_distance G analytic d.value u v (period_pos _).le).mp near
    ((link d marks L H e).act z)

theorem candidate_width {R : ℕ}
    (cut : d.length ≤ n) (fixed : ∀ i, (marks i).length ≤ n)
    (crossing : ∀ i, (L i).length ≤ n)
    (short : ∀ y, (H y).length ≤ R*n)
    (u : Scale.Support G.family.system n) :
    tolerance (((5+R)*n:ℕ) * symbolCost G) ≤ (candidate d marks L H e u).width := by
  refine le_trans ?_ (Piece.width_lower _)
  apply tolerance_anti
  apply mul_le_mul_of_nonneg_right _ (generator_cost_nn G)
  apply Nat.cast_le.mpr
  change n + d.length + ((L e.2.2.1.2).length +
    (d.length + ((marks e.2.1).length + (H e.2.2.2).length))) ≤ _
  linarith only [cut,fixed e.2.1,crossing e.2.2.1.2,short e.2.2.2]

end Stage
end DistinctPressure.PacketGain
