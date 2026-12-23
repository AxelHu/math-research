import CutOverlaps.PlaceSelectPortLength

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
theorem qualify {α c : ℝ} {H T : ℕ}
    {L : Type} (w : X → List A) (head : ∀ x, u.word x = w x ++ k.a)
    (old : Word Q.q.R m → L) (o : Disks.Window φ I k.a k.B n b E H T)
    (low : n ≤ u.length) (short : k.box.Short u Q m H)
    (first : ∀ v, (w v ++ k.a).length ≤ b*n)
    (second : ∀ v, (k.middle v ++ k.a).length ≤ b*n)
    (last : ∀ v : Word Q.q.R m, (Q.q.row v ++ k.a).length ≤ b*n)
    (hf : Disks.Stable φ I k.a w (u.tag (J*n)) (E*n))
    (hm : ClassStable φ I k.a k.middle k.index (E*n))
    (hh : Disks.Stable φ I k.a Q.q.row old (E*n))
    (pub : Cylinder.count k.Public ≤ α/8*n)
    (stamp : Disks.feeStamp n ≤ α/8*n)
    (load : Cylinder.count X + (Cylinder.count k.Z + Cylinder.count (Word Q.q.R m)) ≤ c*n)
    (many : c ≤ α/2*s) (ample : H ≤ N) (bill : α/8+c ≤ N) :
    Scan.Prepared (T₀) k.i k.y N n t h ∧
    ∀ l : ℕ, Scan.Reverse (T₀) φ I (tripleLabel (u.tag (J*n) ∘ X₀) E₀ (old ∘ V₀))
      l (T*l*n) (α*l*n) := by
  have len (v : (T₀).R) : ((T₀).word v).length ≤ H*n := short v.1.1 v.1.2 v.2
  refine ⟨⟨⟨k.draw Q u κ⟩,?_,?_⟩,?_⟩
  · intro v
    refine ⟨?_,(len v).trans (Nat.mul_le_mul_right n ample)⟩
    change n ≤ (k.box.spell u Q v.1.1 v.1.2 v.2).length
    simp only [Box.spell,List.length_append,u.len]
    omega
  · have all : Function.Injective (fun x : (T₀).R => (X₀ x,E₀ x,V₀ x)) := by
      intro x y eq
      obtain ⟨a,b⟩ := Prod.mk.inj eq
      exact Prod.ext (Prod.ext (Prod.mk.inj b).1 (Prod.mk.inj b).2) a
    refine ((k.pattern Q w m).total all).trans ?_
    linarith only [pub,load,mul_le_mul_of_nonneg_right bill (Nat.cast_nonneg n)]
  exact (k.acts Q u κ w head).reverse o (NeZero.pos s) len first second last hf hm hh
    (paid (NeZero.pos s) many pub stamp load)

end Kit
end Port

end CutOverlaps.History.Sets
