import CutOverlaps.HistoryOrientEdges

/-! A budget for the exterior. The two flanks use at most 10n and
(R+4)n letters, independently of the size b of the inner gate. -/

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

local notation "E₁" => Edges Q.q.R X s j t h m

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    {a c₀ δ η : ℝ} {B₀ R C c : ℕ} {label : Cells k.Γ}

/-- The extra unit at the end pays for the mixture over exterior data. -/
def allowance (B₀ R : ℕ) := d.P*10+1 + (B₀+2) + (d.P*(R+4)+1) + 1

theorem edge_fee (U : List A) {v : ℕ} (size : U.length ≤ v*n)
    (tax : Split.tax d ≤ n) : Split.fee d U ≤ (((d.P*v+1)*n : ℕ):ℝ) := by
  refine (cost_length d U size).trans ?_
  push_cast
  linarith only [tax]

omit [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X] [NeZero s] [NeZero j] in
theorem edge_fees (p : k.Margins n) (len : u.length ≤ n+h)
    (old : ∀ w : Word Q.q.R m, (Q.q.row w).length ≤ R*n)
    (tax : Split.tax d ≤ n) (z : E₁) :
    Split.fee d (k.leftEdge Q u z) ≤ (((d.P*10+1)*n : ℕ):ℝ) ∧
    Split.fee d (k.rightEdge Q z) ≤ (((d.P*(R+4)+1)*n : ℕ):ℝ) := by
  rcases z with ⟨w,x,v,y,f,o,z⟩
  have high := p.high
  constructor
  · refine edge_fee d _ ?_ tax
    have front := p.outer (w,x,v,y,Classical.arbitrary _)
    have bridge := p.stem (w,x,v,y,Classical.arbitrary _)
    simp only [leftEdge,List.length_append,u.len]
    omega
  refine edge_fee d _ ?_ tax
  have tail := p.tail f
  have guard := p.guard
  have width := old o
  simp only [rightEdge,List.length_append,Nat.add_mul]
  omega

omit [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [NeZero s] [NeZero j] in
theorem paired (head : Split.Batch d n B₀ a c₀ k.H.ν k.H.word) (small : c₀ ≤ n)
    (gate : Oriented.Small d n b N j δ a η c k.γ k.G k.idx label)
    (short : c ≤ n) (pos : 0 < δ) :
    Split.Batch d n (B₀+b) a (((B₀+2)*n : ℕ):ℝ) k.pairLaw k.middle ∧
    Oriented.Good d j δ (b*n) ((B₀+2)*n) ((B₀+2)*n) k.pairLaw k.middle := by
  have hc : (c:ℝ) ≤ n := Nat.cast_le.mpr short
  constructor
  · refine (head.concat gate.batch).weaken ?_
    push_cast
    linarith only [small,hc,mul_nonneg (Nat.cast_nonneg (α := ℝ) B₀)
      (Nat.cast_nonneg (α := ℝ) n)]
  have seed : Oriented.Good d j δ 0 ((B₀+1)*n) 0 k.H.ν k.H.word := by
    apply Oriented.Good.aux
    intro z
    refine (head.high z).trans ?_
    push_cast
    linarith only [small]
  have both := Oriented.Good.concat pos.le seed gate.profile
  simp only [Nat.zero_add] at both
  refine both.weaken pos.le ?_ ?_ <;> simp only [Nat.add_mul,one_mul] <;> omega

end Kit
end Port

end CutOverlaps.History.Sets
