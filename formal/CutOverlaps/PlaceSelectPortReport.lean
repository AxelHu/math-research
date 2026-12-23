import CutOverlaps.PlaceSelectPortShape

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
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    {W : Plan φ I (Fintype.card A)} (Q : Slotted W.S)
    [Nonempty ↥(level F n)] [MeasurableSpace ↥(level F n)] [MeasurableSingletonClass ↥(level F n)]
    (κ : Measure ↥(level F n)) [IsProbabilityMeasure κ]
    (hn : 0 < n)

local notation "u" => front d.base k.a hn
local notation "m₀" => repeats d.base W Q n
local notation "q₀" => k.box.draw u Q κ m₀

set_option maxHeartbeats 1400000 in
theorem report {α : ℝ} {H T : ℕ}
    (large : Q.slots ≤ n) (base : 2 ≤ b) (timely : k.Margins n)
    (window : Disks.Window φ I k.a k.B n b E H T)
    (short : k.box.Short u Q m₀ H)
    (second : ∀ v, (k.middle v).length + n ≤ b*n)
    (last : ∀ v : Word Q.q.R m₀, (Q.q.row v).length + n ≤ b*n)
    (high : stamp W Q J ≤ E)
    (apart : Apart φ I k.middle k.index)
    (hm : ClassStable φ I k.a k.middle k.index (E*n))
    (cheap : fixed s j (Cylinder.count k.U) ≤ α/16*n)
    (tiny : Disks.feeStamp n ≤ α/16*n)
    (low : Cylinder.count k.U ≤ n)
    (many : rate A Q.q.R b (W.b+1) ≤ α/2*s) (pa : 0 < α)
    (ample : H ≤ N) (bill : α/8+rate A Q.q.R b (W.b+1) ≤ N) :
    Scan.Prepared (q₀) k.i k.y N n t h ∧
    ∀ l : ℕ, Scan.Reverse (q₀) φ I (k.box.caption d.base Q u κ m₀ (J*n)) l (T*l*n) (α*l*n) := by
  letI : Nonempty A := ⟨i⟩
  obtain ⟨hf,hh⟩ := stable_labels d.base W Q k.a hn large high
  have guard := timely.guard.trans timely.high
  have load := rate_bound (F := F) (Y := Q.q.R) apart ⟨0,d.origin⟩
    (fun v => (Nat.le_add_right _ _).trans (second v)) low (repeats_bound d.base W Q large)
  have up : Disks.feeStamp n ≤ α/8*n :=
    tiny.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  refine k.qualify Q u κ (Shield.spelling F) (fun _ => rfl) (Q.q.oldTag d.base k.a (J*n))
    window (Nat.le_add_right n k.a.length) short ?_ ?_ ?_ hf hm hh
    (k.public_small cheap tiny (timely.time.trans timely.high) timely.high) up load many ample bill
  · intro v
    rw [List.length_append,(spelling_spec F v).1]
    have wide := Nat.mul_le_mul_right n base
    omega
  · intro v
    rw [List.length_append]
    exact (Nat.add_le_add_left guard _).trans (second v)
  intro v
  rw [List.length_append]
  exact (Nat.add_le_add_left guard _).trans (last v)

end Kit
end Port

end CutOverlaps.History.Sets
