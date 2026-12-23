import CutOverlaps.ClockPacketMass
import CutOverlaps.StepMean

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Phase Components
open scoped Classical
variable {K : Set unitInterval} (q : Source K) {l m L : ℕ}

/-- Fresh path first, observed prefix second. -/
def renew (l : ℕ) (z : Path q.A × Path q.A) :=
  splice l (z.2,shift (-(l : ℤ)) z.1)

theorem renew_law (l : ℕ) :
    MeasurePreserving (renew q l) (q.paths.prod q.paths) q.paths := by
  have s : MeasurePreserving (splice l) (q.paths.prod q.paths) q.paths :=
    ⟨measurable_splice _, Line.independent_splice q.ν _⟩
  have t : MeasurePreserving (shift (-(l:ℤ))) q.paths q.paths :=
    ⟨measurable_shift _, Line.independent_shift q.ν _⟩
  have e : MeasurePreserving id q.paths q.paths := ⟨measurable_id,Measure.map_id⟩
  exact s.comp ((e.prod t).comp Measure.measurePreserving_swap)

theorem renew_word (l : ℕ) (y x : Path q.A) :
    block 0 l (renew q l (y,x)) = block 0 l x := by
  funext i
  have h : (i.val:ℤ) < l := by exact_mod_cast i.isLt
  simp only [renew,block,Nat.cast_zero,zero_add,splice,if_pos h]

theorem renew_tail (l : ℕ) (y x : Path q.A) (i : ℤ) (hi : 0 ≤ i) :
    shift l (renew q l (y,x)) i = y i := by
  simp only [renew,shift,splice,if_neg (show ¬i+(l:ℤ) < l by omega),add_neg_cancel_right]

theorem renew_next (l m : ℕ) (y x : Path q.A) :
    block 0 m (shift l (renew q l (y,x))) = block 0 m y :=
  funext fun i => renew_tail q l y x _ (by omega)

theorem renew_point (l : ℕ) (y x : Path q.A) :
    q.output (renew q l (y,x)) = composeMaps q.f l x (q.output y) := by
  have same : q.output (shift l (renew q l (y,x))) = q.output y := by
    rw [Source.output,Line.point_eq q.model]
    exact congrArg Subtype.val (q.model.observation.reads_future
      q.model.observation.on_core _ _ (renew_tail q l y x))
  rw [q.unroll l (renew q l (y,x)),same,maps_agree q.f l (renew_word q l y x)]

end DistinctPressure.PacketGain.Clock
