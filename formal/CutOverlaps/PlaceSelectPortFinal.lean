import CutOverlaps.PlaceSelectPortReport
import CutOverlaps.PlaceSelectPortBudget

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Port
open Shield Cells Dictionary DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)

variable (W : Plan φ I (Fintype.card A)) (Q : Slotted W.S)

/- Uniform row reports. Marker abundance, the common marker alphabet
and the two precision exponents are fixed before the packet law. -/
set_option maxHeartbeats 1200000 in
theorem select {α : ℝ} {j b : ℕ} [NeZero j]
    (pos : 0 < α) (room : 2 ≤ b) (c H : ℕ) (extra : ℝ)
    (clock : ℕ → ℕ) (growth : ∃ v : ℕ, ∀ᶠ n in atTop, n ≤ v*clock n) :
    ∃ s : ℕ, 0 < s ∧ ∃ (B : Fin s → List A) (N T : ℕ),
      ∀ [NeZero s], ∀ᶠ n in atTop, ∀ [Nonempty ↥(level F n)] [MeasurableSpace ↥(level F n)]
      [MeasurableSingletonClass ↥(level F n)] (κ : Measure ↥(level F n)) [IsProbabilityMeasure κ]
      (hn : 0 < n) (k : Kit A s j (clock n) (clock n)),
      k.B = B → k.a = List.replicate (clock n) i → Cylinder.count k.U ≤ extra →
      k.Margins n →
      let u := front d.base k.a hn
      let m := repeats d.base W Q n
      k.box.Short u Q m H →
      (∀ v, (k.middle v).length + n ≤ b*n) →
      (∀ v : Word Q.q.R m, (Q.q.row v).length + n ≤ b*n) →
      Apart φ I k.middle k.index →
      Scan.Prepared (k.box.draw u Q κ m) k.i k.y N n (clock n) (clock n) ∧
      ∀ l, Scan.Reverse (k.box.draw u Q κ m) φ I (k.box.caption d.base Q u κ m (c*n))
        l (T*l*n) (α*l*n) := by
  obtain ⟨P,st⟩ := stable d b
  let E := max P (stamp W Q c)
  let cost := rate A Q.q.R b (W.b+1)
  obtain ⟨s₀,hs⟩ := exists_nat_gt (cost/(α/2))
  let s := s₀ + 1
  have many : cost ≤ α/2*s := (div_le_iff₀' (half_pos pos)).mp
    (hs.le.trans (Nat.cast_le.mpr (Nat.le_succ _)))
  obtain ⟨_,B,_,_,select⟩ := (Disks.markers d.base growth s b E).exists
  obtain ⟨T,ready⟩ := select H
  obtain ⟨N,high⟩ := exists_nat_gt (α/8+cost)
  refine ⟨s,Nat.succ_pos _,B,max H N,T,?_⟩
  intro _
  filter_upwards [ready,Kit.cheap pos s j extra,eventually_ge_atTop Q.slots]
    with n windows budget long
  intro _ _ _ κ _ hn k marks anchor cheap timely u m short middle old apart
  have ok : Nonempty (Disks.Window φ I k.a k.B n b E H T) := by
    rw [marks,anchor]
    exact windows
  obtain ⟨o⟩ := ok
  have hm := st hn (le_max_left P (stamp W Q c)) k.a k.middle k.index apart (fun v => by
    rw [List.length_append]
    exact (Nat.add_le_add_left (timely.guard.trans timely.high) _).trans (middle v))
  have paid : Kit.fixed s j (Cylinder.count k.U) ≤ α/16*n := by
    have top := budget.1
    unfold Kit.fixed at top ⊢
    linarith only [top,cheap]
  exact k.report d Q κ hn long room timely o short middle old (le_max_right _ _)
    apart hm paid budget.2.1 (cheap.trans budget.2.2) many pos (le_max_left _ _)
    (high.le.trans (Nat.cast_le.mpr (le_max_right _ _)))

end Port

end CutOverlaps.History.Sets
