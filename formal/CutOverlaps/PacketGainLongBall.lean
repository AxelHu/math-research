import CutOverlaps.PacketGainLongPass

/-! Couple the end of the independently sampled short row
to the true stationary point by continuing its word. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open Phase Probe Decision Angles CollisionSum

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l j : ℕ} {X D : Type}

namespace LongRow

open Localization
variable {q : Source K} (r : Original G q)

theorem joint (q : Source K) (k l : ℕ) :
    MeasurePreserving (fun w => (block 0 k w,block 0 l (shift k w))) q.paths
      ((Clock.row q k).prod (Clock.row q l)) := by
  refine Source.forward_split (q := q) k ⟨measurable_block 0 k,rfl⟩
    ⟨measurable_block 0 l,rfl⟩ (fun _ _ h => h) ?_
  exact fun _ _ eq => funext fun i => eq _ (by omega)

theorem small_ball {v : ℕ} {ε p : ℝ}
    (thin : ∀ z : Word q.A l, tolerance (r.row z).cost ≤ ε)
    (room : 6*ε ≤ period v)
    (power : ∀ x, q.seedLaw.real {z | (z:ℝ) ∈ Icc x (x+period v)} ≤ p) :
    SmallBall (Clock.row q l) (fun z => (r.row z).act 0) ε p := by
  intro z
  let S := {t : unitInterval | (t:ℝ) ∈ Icc (z-3*ε) (z-3*ε+period v)}
  have ms : MeasurableSet S := measurable_subtype_coe measurableSet_Icc
  have mp : MeasurePreserving (block 0 l) q.paths (Clock.row q l) :=
    ⟨measurable_block 0 l,rfl⟩
  rw [←mp.measureReal_preimage (Set.toFinite _).measurableSet.nullMeasurableSet]
  have le : q.seedLaw.real S ≤ p := power _
  rw [←q.seed_map.measureReal_preimage ms.nullMeasurableSet] at le
  refine (measureReal_mono ?_).trans le
  intro w hw
  have span := (History.Tail.span (r.row (block 0 l w)) 0
    (q.seed (shift l w))).trans (thin _)
  rw [Subtype.dist_eq,row r l w (q.seed _),←q.seed_row w l,Real.dist_eq,abs_le] at span
  change dist (((r.row (block 0 l w)).act 0):ℝ) z < 2*ε at hw
  rw [Real.dist_eq,abs_lt] at hw
  change (q.seed w:ℝ) ∈ Icc _ _
  exact ⟨by linarith only [hw,span],by linarith only [room,hw,span]⟩

end LongRow
end DistinctPressure.PacketGain
