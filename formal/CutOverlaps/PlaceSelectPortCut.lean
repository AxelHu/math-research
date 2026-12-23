import CutOverlaps.PlaceSelectPortKit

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
local notation "X₀" => k.box.target (m := m) u Q κ
local notation "E₀" => k.box.outside (m := m) u Q κ
local notation "V₀" => k.box.copies (m := m) u Q κ

set_option maxHeartbeats 1000000 in
def cut : Oriented.Cut (T₀) k.L k.T j where
  X := Clock.Dial t h × Fin s × X
  μ := (Clock.dialLaw t h).prod ((Cylinder.coin s).prod κ)
  Z := Fin s × k.H.X × k.Γ × Fin s × Word Q.q.R m
  ν := (Cylinder.coin s).prod (k.H.ν.prod (k.γ.prod ((Cylinder.coin s).prod (Q.q.roll m))))
  first x := Scan.dial k.i k.y t h x.1 ++ (k.a ++ (k.B x.2.1 ++ u.word x.2.2))
  last z := k.a ++ (k.B z.1 ++ (k.H.word z.2.1 ++ (k.G z.2.2.1 ++
    (k.tail z.2.2.2.1 ++ (Q.q.row z.2.2.2.2 ++ k.a)))))
  put := {
    toFun p := ((((p.1.1.1,p.1.1.2.1,p.1.2,p.2.1,p.2.2.1),
      p.2.2.2.1,p.2.2.2.2.1),p.2.2.2.2.2),p.1.1.2.2)
    invFun p := (((p.1.1.1.1,p.1.1.1.2.1,p.2),p.1.1.1.2.2.1),
      p.1.1.1.2.2.2.1,p.1.1.1.2.2.2.2,p.1.1.2.1,p.1.1.2.2,p.1.2)
    left_inv _ := rfl
    right_inv _ := rfl
  }
  weight := by
    rintro ⟨w,r,x⟩ v ⟨y,a,b,c,z⟩
    change (((k.ρ.prod (k.γ.prod (Cylinder.coin s))).prod (Q.q.roll m)).prod κ).real
      {((((w,r,v,y,a),b,c),z),x)} = _
    simp only [ρ,beginLaw,Split.prod_weight]
    ring
  shape := by
    rintro ⟨w,r,x⟩ v ⟨y,a,b,c,z⟩
    change k.outer (w,r,v,y,a) ++ (u.word x ++
      ((k.inner (w,r,v,y,a) ++ (k.G b ++ k.tail c)) ++ (Q.q.row z ++ k.a))) = _
    simp only [outer,inner,List.append_assoc]

end Kit
end Port

end CutOverlaps.History.Sets
