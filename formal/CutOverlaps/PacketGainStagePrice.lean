import CutOverlaps.PacketGainSlotsCost
import CutOverlaps.HistoryStageDraw

/-! The original spelling of the three-marker realization has
the required shape and the seven-copy length budget. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}


theorem Piece.same {x y : Piece G} (length : x.length = y.length)
    (maps : x.value.val = y.value.val) : x = y := by
  obtain ⟨m,a⟩ := x
  obtain ⟨n,b⟩ := y
  change m = n at length
  subst n
  exact congrArg (Piece.mk m) (Subtype.ext maps)

theorem Piece.join_assoc (x y z : Piece G) :
    (x.join y).join z = x.join (y.join z) :=
  Piece.same (Nat.add_assoc _ _ _) (mul_assoc _ _ _)

theorem Piece.empty_left (x : Piece G) : (Piece.empty G).join x = x :=
  Piece.same (Nat.zero_add _) (one_mul _)

theorem Piece.empty_right (x : Piece G) : x.join (Piece.empty G) = x :=
  Piece.same (Nat.add_zero _) (mul_one _)

namespace Stage

variable {s : ℕ} [NeZero s] {Z : Type} [MeasurableSpace Z] [MeasurableSingletonClass Z]
    [Fintype Z] [Nonempty Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (d : Piece G) (marks : Fin s → Piece G) (A L M : Z → Piece G)
    {θ η width C R : ℝ}
local notation "T" => CutOverlaps.History.Cylinder.three ν d marks A L M

theorem bridge (e : Tickets s × Z) :
    (T).bridge e = ((L e.2).join (d.join (marks e.1.2.1))).join
      ((M e.2).join (d.join (d.join (marks e.1.2.2)))) := by
  change ((L e.2).join (CutOverlaps.History.Cylinder.strip d (marks e.1.2.1) (M e.2))).join
    (d.join (marks e.1.2.2)) = _
  simp only [CutOverlaps.History.Cylinder.strip,Piece.join_assoc]

theorem priced (nn : 0 ≤ C) (short : (d.length:ℝ) ≤ θ*n+C)
    (fixed : ∀ i, ((marks i).length:ℝ) ≤ C)
    (clock : ∀ z, ((A z).length:ℝ) ≤ θ*n+Real.sqrt n+C)
    (link : ∀ z, ((L z).length:ℝ) ≤ C)
    (scale : ∀ z, Pressure.loss G.family.system.scale (M z).value.val ≤ width+C) :
    (T).Priced n θ width (6*C) := by
  refine ⟨short.trans (by linarith only [nn]),?_,?_⟩
  · intro e
    change (((A e.2).length+d.length+(marks e.1.1).length:ℕ):ℝ) ≤ _
    push_cast
    linarith only [clock e.2,fixed e.1.1,short,nn]
  intro e
  refine ⟨_,_,_,bridge ν d marks A L M e,?_,(scale e.2).trans (by linarith only [nn])⟩
  change (((L e.2).length+(d.length+(marks e.1.2.1).length):ℕ):ℝ) +
    ((d.length+(d.length+(marks e.1.2.2).length):ℕ):ℝ) ≤ _
  push_cast
  linarith only [link e.2,fixed e.1.2.1,fixed e.1.2.2,short]

end Stage
end DistinctPressure.PacketGain
