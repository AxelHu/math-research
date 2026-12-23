import CutOverlaps.PlaceSelectBaselineCheap

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

variable {M : ℕ} (W : Plan φ I M) (Q : Slotted W.S)

variable {c C : ℕ} {δ : ℝ}

def Affordable (a : Target φ I M n ↥(level F n)) (w : List A) (c C : ℕ) (δ : ℝ) : Prop :=
  let m := repeats p W Q n
  ∀ (B : Box A) [Nonempty ↥(level F n)] [MeasurableSpace ↥(level F n)]
    [MeasurableSingletonClass ↥(level F n)] (κ : Measure ↥(level F n)) [IsProbabilityMeasure κ],
    (∀ x, κ.real {x} = p.mass n x) → B.last = w →
    Scan.LowCost (B.draw a Q κ m) φ I (B.caption p Q a κ m (c*n)) (C*n) (δ*n)

theorem affordable (live : 1 ≤ M) (a : Target φ I M n ↥(level F n)) (w : List A)
    (pos : 0 < n) {d : ℕ} (high : c ≤ d) (room : C+1 ≤ d)
    (pay : expense p W Q a w (d*n) - expense p W Q a w (c*n) ≤ δ*n) :
    Affordable p W Q a w c C δ := by
  intro B _ _ _ κ _ law last
  have bound := Nat.mul_le_mul_right n room
  rw [Nat.succ_mul] at bound
  refine B.low_cost p Q a κ law live (Nat.mul_le_mul_right n high)
    ((Nat.add_le_add_left (show 1 ≤ n from pos) _).trans bound) ?_
  rw [last]
  exact pay

theorem select_baseline (live : 1 ≤ M)
    (a : ∀ n : ℕ, 0 < n → Target φ I M n ↥(level F n)) (w : ℕ → List A)
    (pos : 0 < δ) (start : ℕ) :
    ∃ c ≥ start, ∃ j : ℕ → ℕ, StrictMono j ∧ (∀ i, 0 < j i) ∧
      ∀ C : ℕ, ∀ᶠ i in atTop, ∀ h : 0 < j i, Affordable p W Q (a (j i) h) (w (j i)) c C δ := by
  let H := fun c i : ℕ => expense p W Q (a (i+1) i.succ_pos) (w (i+1)) (c*(i+1))
  have grows : Tendsto Nat.succ atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have bounds (c : ℕ) : ∀ᶠ i in atTop, 0 ≤ H c i ∧ H c i ≤
      (Cylinder.count A + Cylinder.count Q.q.R * (W.b+1:ℝ)) * Nat.succ i := by
    filter_upwards [grows.eventually (eventually_ge_atTop Q.slots)] with i hi
    exact expense_bound p W Q _ _ _ hi
  obtain ⟨c,big,j,mono,bill⟩ := stable_accuracy H _ grows start
    ((bounds start).mono fun _ h => h.1) (fun d => (bounds d).mono fun _ h => h.2) pos
  refine ⟨c,big,fun i => j i + 1,fun _ _ lt => Nat.succ_lt_succ (mono lt),fun _ => Nat.succ_pos _,?_⟩
  intro C
  let d := max c (C+1)
  filter_upwards [bill d (big.trans (le_max_left _ _))] with i pay
  intro h
  exact affordable p W Q live _ _ h (le_max_left _ _) (le_max_right _ _) pay

end Shield

end CutOverlaps.History.Sets
