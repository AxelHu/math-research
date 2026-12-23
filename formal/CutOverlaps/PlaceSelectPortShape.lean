import CutOverlaps.PlaceSelectPortQualify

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

def stem (z : k.Y) := Oriented.link k.L k.T z.2.2.1 ++ (k.a ++ k.B z.2.2.2.1)

omit [NeZero s] [NeZero j] in
theorem inner_eq (z : k.Y) : k.inner z = k.stem z ++ k.H.word z.2.2.2.2 := by
  simp only [inner,stem,List.append_assoc]

structure Margins (k : Kit A s j t h) (n : ℕ) : Prop where
  time : t ≤ h
  high : h ≤ n
  guard : k.a.length ≤ h
  marks : ∀ x, (k.B x).length ≤ h
  link : ∀ v : Selector j, (Oriented.link k.L k.T v).length ≤ h

variable {k}

omit [NeZero s] [NeZero j] in
theorem Margins.outer (p : k.Margins n) (z : k.Y) : (k.outer z).length ≤ 5*h := by
  simp only [Kit.outer,List.length_append,Scan.dial_length]
  have m := p.marks z.2.1
  have u := z.1.2.isLt
  have v := p.time
  have w := p.guard
  omega

omit [NeZero s] [NeZero j] in
theorem Margins.stem (p : k.Margins n) (z : k.Y) : (k.stem z).length ≤ 3*h := by
  simp only [Kit.stem,List.length_append]
  have m := p.marks z.2.2.2.1
  have u := p.link z.2.2.1
  have w := p.guard
  omega

omit [NeZero s] [NeZero j] in
theorem Margins.tail (p : k.Margins n) (z : Fin s) : (k.tail z).length ≤ 3*h := by
  simp only [Kit.tail,List.length_append]
  have m := p.marks z
  have w := p.guard
  omega

omit [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem Margins.short {R : ℕ} (p : k.Margins n)
    (mid : ∀ v, (k.middle v).length ≤ b*n)
    (old : ∀ v : Word Q.q.R m, (Q.q.row v).length ≤ R*n)
    (len : u.length ≤ n+h) :
    k.box.Short u Q m (b+R+14) := by
  rintro ⟨y,z,w⟩ v x
  change (k.outer y ++ (u.word x ++
    ((k.inner y ++ (k.G z ++ k.tail w)) ++ (Q.q.row v ++ k.a)))).length ≤ _
  have size := mid (y.2.2.2.2,z)
  simp only [middle,List.length_append] at size
  simp only [inner_eq,List.length_append,u.len,Nat.add_mul]
  have o := p.outer y
  have r := p.stem y
  have g := p.tail w
  have base := p.guard
  have long := p.high
  have before := old v
  omega

end Kit
end Port

end CutOverlaps.History.Sets
