import CutOverlaps.ClockPacketVisit
import CutOverlaps.ClockPacketDetection
import CutOverlaps.ClockPacketNear

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m d : ℕ} {x y : ℝ}

variable {v c j L : ℕ} {B u η α : ℝ} (D : Distortion.Data G.map Line.segment)

structure Settings (B u η α : ℝ) (c : ℕ) : Prop where
  big : 1 ≤ B
  pos : 0 < u
  small : u ≤ 1
  base : period c ≤ u
  signal : 0 < η
  accuracy : error B u ≤ α*η/2

def margin (B η α : ℝ) (c m : ℕ) :=
  credit B (2^(c+tick D m)) η α

omit [Fintype σ] [Nonempty σ] in
theorem margin_pos (h : Settings B u η α c) (pa : 0 < α) (m : ℕ) :
    0 < margin D B η α c m := credit_pos h.big (by positivity) h.signal pa

theorem target (set : Settings B u η α c) (regular : Smooth D B)
    (P Q J : Piece G) {d : ℝ}
    (a : α ≤ |d|) (b : |d| ≤ B)
    (fit : ∀ x ∈ Line.segment, |line P (line J x)/period v + d -
        line Q (line J x)/period v| ≤ u/4)
    (fine : period L ≤ u*period v/8)
    (cj : c ≤ j) (good : Good q η j)
    (hit : crossing c (tick D m) v j (History.Tail.charge D (P.join J))) :
    Responds q (line (P.join J)) (line (Q.join J)) L (u*period v/8) (margin D B η α c m) := by
  obtain ⟨g,t,win⟩ := good
  obtain ⟨V,scale⟩ := regular.2 (P.join J)
  obtain ⟨ratio,cap⟩ := cross_scale set.base hit
  have le : period j ≤ period c := tolerance_anti (by exact_mod_cast cj)
  refine detect t (scale_div scale (period_pos v))
    ⟨set.pos,set.small,le.trans set.base,ratio,set.big⟩ cap set.signal win a b set.accuracy
    (period_pos v) fine (fun _ _ => rfl) ?_
  intro x hx
  rw [line_join _ _ hx,line_join _ _ hx]
  exact fit x hx

end DistinctPressure.PacketGain.Clock
