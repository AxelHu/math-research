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
theorem acts (V : X → List A) (head : ∀ x, u.word x = V x ++ k.a) :
    (k.pattern Q V m).Acts (T₀) k.a k.B X₀ E₀ V₀ := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro x
    change k.outer x.1.1.1 ++ (u.word x.2 ++
      ((k.inner x.1.1.1 ++ (k.G x.1.1.2.1 ++ k.tail x.1.1.2.2)) ++
        (Q.q.row x.1.2 ++ k.a))) = _
    simp only [head,Pattern.render,pattern,Box.target,Box.outside,Box.copies,
      outer,inner,middle,tail,List.append_assoc]
  · let law := (Oriented.selector j).prod ((Cylinder.coin s).prod k.H.ν)
    have one := ((Cylinder.fair_coin s).left law).right (Clock.dialLaw t h)
    exact (((one.left (k.γ.prod (Cylinder.coin s))).left (Q.q.roll m)).left κ).map
      (fun z => ((),z.2))
  · have two := ((((Cylinder.fair_coin s).left k.H.ν).right (Oriented.selector j)).right
      (Cylinder.coin s)).right (Clock.dialLaw t h)
    exact (((two.left (k.γ.prod (Cylinder.coin s))).left (Q.q.roll m)).left κ).map
      (fun z => (k.idx z.1.1.2.1,z.1.1.1.2.2.2.2,z.1.1.2.1))
  · have three := ((Cylinder.fair_coin s).right k.γ).right k.ρ
    exact ((three.left (Q.q.roll m)).left κ).map (fun z => ((),z.1.2))
  · apply Cylinder.flip (q := Scan.records (T₀))
    exact independent_reads
      (show MeasurePreserving id (T₀).ν ((k.box.ν.prod (Q.q.roll m)).prod κ)
        from MeasurePreserving.id _)
      ((label (Prod.fst : k.box.E × Word Q.q.R m → k.box.E)).pair (label Prod.snd))
      (label id)
  apply Cylinder.flip (q := Scan.records (T₀))
  exact independent_reads (k.box.joint (m := m) u Q κ) (label id) (label id)

end Kit
end Port

end CutOverlaps.History.Sets
