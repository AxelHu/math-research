import CutOverlaps.ClockPacketNodes
import CutOverlaps.ClockPacketAverage

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase Pressure Pressure.Interval History.Cylinder
open scoped Classical

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {K : Set unitInterval} {q : Source K} {r : Original G q}
    {f g : σ} {s h m d : ℕ} {x y : ℝ}

theorem first_action (r : Original G q) (w : Word q.A m) (hm : 0 < m)
    (y : unitInterval) : ∃ z, (r.row w).act y = (r.piece (w ⟨0,hm⟩)).act z := by
  have along (n : ℕ) (u : Path q.A) (z : unitInterval) :
      ∃ a, (r.path (n+1) u).act z = (r.piece (u 0)).act a := by
    induction n generalizing z with
    | zero => exact ⟨z,rfl⟩
    | succ n ih => exact ih ((r.piece (u (n+1 : ℕ))).act z)
  have at0 : MobiusOverlaps.Cuts.extend w 0 = w ⟨0,hm⟩ := by
    simpa only [block,Fin.val_mk,Nat.cast_zero,zero_add]
      using congrFun (read_extend w) ⟨0,hm⟩
  rw [← at0]
  cases m with
  | zero => omega
  | succ n => exact along n _ _

theorem Draw.near (p : Draw r f g s h) (hm : 1 ≤ m)
    (hx : x ∈ Line.segment) (gx : G.map g x = x)
    (i : Fin d) (j : Fin (s+1)) (e : j.val = i.val) {w : Word p.Wheel m}
    (hw : w ∈ p.ready m j) (t : Fin (h+1)) (hy : y ∈ Line.segment) :
    |line (r.row (p.run t w)) y - nodes G f x d i| ≤ G.hi^(s-d) := by
  obtain ⟨a,ha⟩ := first_action r (p.run t w) hm ⟨y,hy⟩
  let z := p.roll t (w ⟨0,hm⟩)
  have same : z.1.1 = j := (p.ready_at hw ⟨0,hm⟩).1
  let u := (anchor G f z.1.2.val).act ((p.rest z.2).act a)
  have eq : line (r.row (p.run t w)) y = line (mark G f g s j) u := by
    rw [line_apply _ hy,ha,line_apply _ u.property]
    change ((r.piece (p.build z.1 z.2)).act a : ℝ) = _
    rw [p.action,dial,Piece.join_act,same]
  rw [eq,mark,line_join _ _ u.property,e,nodes]
  have q' := (bounds (anchor G f i.val) (line_maps (anchor G g (s-i.val)) u.property) hx).2
  refine q'.trans ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ G.family.hi_nonneg
    G.hi_lt.le)).trans ?_)
  have l := History.Cylinder.span (anchor G g (s-i.val)) _ u.property x hx
  rw [fixes hx gx] at l
  exact l.trans (pow_le_pow_of_le_one G.family.hi_nonneg G.hi_lt.le
    (by change s-d ≤ s-i.val; omega))

end DistinctPressure.PacketGain.Clock
