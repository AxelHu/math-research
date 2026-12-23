import CutOverlaps.HistoryOrientAllowance

/-! The actual three-segment law carries the full tape for the short
list argument, and a potentially shorter profile for the long gate.
Neither estimate charges entropy for the exterior records. -/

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

set_option maxHeartbeats 1800000 in
theorem estimates (pay : allowance d B₀ R ≤ C) (p : k.Margins n)
    (len : u.length ≤ n+h)
    (old : ∀ w : Word Q.q.R m, (Q.q.row w).length ≤ R*n)
    (tax : Split.tax d ≤ n)
    (head : Split.Batch d n B₀ a c₀ k.H.ν k.H.word) (small : c₀ ≤ n)
    (gate : Oriented.Small d n b N j δ a η c k.γ k.G k.idx label)
    (short : c ≤ n) (pos : 0 < δ) :
    Split.Batch d n (B₀+b) a ((C*n : ℕ):ℝ) (T₀).ν (T₀).word ∧
    Oriented.Good d j δ (b*n) (C*n) (C*n) (T₀).ν (T₀).word ∧
    (T₀).Contracts φ I (b*n) := by
  let w := (d.P*10+1)*n + (B₀+2)*n + (d.P*(R+4)+1)*n
  have room : w+n ≤ C*n := by
    have hw : w+n = allowance d B₀ R*n := by
      unfold w allowance
      ring
    exact hw.le.trans (Nat.mul_le_mul_right n pay)
  obtain ⟨batch,profile⟩ := k.paired d head small gate short pos
  have edges := k.edge_fees Q u d p len old tax
  let μ := edgeLaw Q κ s j t h m
  have combined : Split.Batch d n (B₀+b) a (Split.tax d+w) (μ.prod k.pairLaw)
      (k.packWord Q u) := by
    apply Split.Batch.mix
    intro z
    dsimp only [w]
    rw [Nat.cast_add,Nat.cast_add]
    exact batch.surround _ _ (edges z).1 (edges z).2
  have full : Oriented.Good d j δ (b*n) (C*n) (C*n) (μ.prod k.pairLaw)
      (k.packWord Q u) := by
    apply Oriented.Good.mix
    intro z
    have h := profile.surround pos.le _ _ (edges z).1 (edges z).2
    have le : w ≤ C*n := (Nat.le_add_right _ _).trans room
    exact h.weaken pos.le le ((Nat.le_add_right _ _).trans le)
  have all := full.reindex (k.unpack Q u κ) (k.unpack_weight Q u κ) (k.unpack_shape Q u κ)
  refine ⟨?_,all,?_⟩
  · refine (combined.reindex (k.unpack Q u κ) (k.unpack_weight Q u κ)
      (k.unpack_shape Q u κ)).weaken ?_
    have cap := Nat.cast_le (α := ℝ) |>.mpr room
    rw [Nat.cast_add] at cap
    linarith only [cap,tax]
  intro x z hz
  exact (Split.slope d ((T₀).word x) hz).2.trans (tolerance_anti (all.low x))

end Kit
end Port

end CutOverlaps.History.Sets
