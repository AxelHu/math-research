import CutOverlaps.PlaceSelectPortPublic
import CutOverlaps.PlaceSelectPortBudget
import CutOverlaps.HistoryOrientGates

/-! Expose the independent pair of stopping records by permuting all
other data into a single exterior record. This is a weight-preserving
bijection on records, even if their words have exact overlaps. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Port
open Shield Cells Dictionary DistinctPressure.PacketGain
namespace Kit

variable {s j t h b E N J M : ℕ} [NeZero s] [NeZero j] (k : Kit A s j t h)
    {X : Type} [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {W : Plan φ I M} (Q : Slotted W.S) (u : Target φ I M n X)
    (κ : Measure X) [IsProbabilityMeasure κ]

local notation "T₀" => k.box.draw u Q κ m

abbrev Edges (R X : Type) (s j t h m : ℕ) :=
  Clock.Dial t h × Fin s × Selector j × Fin s × Fin s × Word R m × X

local notation "E₁" => Edges Q.q.R X s j t h m

abbrev edgeLaw (s j t h m : ℕ) [NeZero s] [NeZero j] : Measure (Edges Q.q.R X s j t h m) :=
  (Clock.dialLaw t h).prod ((Cylinder.coin s).prod ((Oriented.selector j).prod
    ((Cylinder.coin s).prod ((Cylinder.coin s).prod ((Q.q.roll m).prod κ)))))

abbrev pairLaw := k.H.ν.prod k.γ

def unpack : (T₀).R ≃ E₁ × k.Z where
  toFun p := ((p.1.1.1.1,p.1.1.1.2.1,p.1.1.1.2.2.1,p.1.1.1.2.2.2.1,p.1.1.2.2,p.1.2,p.2),
    p.1.1.1.2.2.2.2,p.1.1.2.1)
  invFun p := ((((p.1.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2.1,p.2.1),
    p.2.2,p.1.2.2.2.2.1),p.1.2.2.2.2.2.1),p.1.2.2.2.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

set_option maxHeartbeats 1000000 in
theorem unpack_weight (z : (T₀).R) :
    (T₀).ν.real {z} =
      ((edgeLaw Q κ s j t h m).prod k.pairLaw).real {k.unpack Q u κ z} := by
  rcases z with ⟨⟨⟨⟨w,p,v,q,a⟩,b,f⟩,o⟩,x⟩
  change (((k.ρ.prod (k.γ.prod (Cylinder.coin s))).prod (Q.q.roll m)).prod κ).real
      {((((w,p,v,q,a),b,f),o),x)} =
      ((edgeLaw Q κ s j t h m).prod k.pairLaw).real {((w,p,v,q,f,o,x),a,b)}
  simp only [ρ,beginLaw,edgeLaw,pairLaw,Split.prod_weight]
  ring

def leftEdge (z : E₁) : List A :=
  let y : k.Y := (z.1,z.2.1,z.2.2.1,z.2.2.2.1,Classical.arbitrary _)
  k.outer y ++ (u.word z.2.2.2.2.2.2 ++ k.stem y)

def rightEdge (z : E₁) : List A := k.tail z.2.2.2.2.1 ++ (Q.q.row z.2.2.2.2.2.1 ++ k.a)

def packWord (p : E₁ × k.Z) : List A :=
  k.leftEdge Q u p.1 ++ (k.middle p.2 ++ k.rightEdge Q p.1)

set_option maxHeartbeats 1000000 in
theorem unpack_shape (z : (T₀).R) :
    (T₀).word z = k.packWord Q u (k.unpack Q u κ z) := by
  rcases z with ⟨⟨⟨⟨w,p,v,q,a⟩,b,f⟩,o⟩,x⟩
  change k.outer (w,p,v,q,a) ++ (u.word x ++
    ((k.inner (w,p,v,q,a) ++ (k.G b ++ k.tail f)) ++ (Q.q.row o ++ k.a))) =
      k.packWord Q u ((w,p,v,q,f,o,x),a,b)
  simp only [packWord,leftEdge,rightEdge,outer,stem,middle,inner,List.append_assoc]

end Kit
end Port

end CutOverlaps.History.Sets
