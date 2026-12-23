import CutOverlaps.PlaceSelectSplitTape

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {a b c δ e t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable {s : ℕ} {T R : Test A}

def Slot.mean (S : Slot d n a s c) : Test A := fun g => ∑ i, S.w i * g (S.word i)

theorem Slot.tape (S : Slot d n a s c) : Tape d n a s c S.mean := by
  have h := Tape.put S (k := 0) (e := 0) (tail := fun _ => pure [])
    (fun _ => Tape.nil le_rfl)
  have e : S.follow (fun _ => pure []) = S.mean := by
    funext g
    simp only [follow,pure,List.append_nil,mean]
  rwa [e,Nat.add_zero,add_zero] at h

namespace Sep
variable (p : Sep d a)

def stopped (pos : 0 ≤ a) (n : ℕ) : Slot d n (a*n) 1 (p.extra+tax d) where
  X := (p.stop n).X
  w := (p.stop n).w
  nn i := ((p.stop n).positive i).le
  total := (p.stop n).total
  word := (p.stop n).word
  single := le_rfl
  extra := add_nonneg p.extra_nn (tax_nn _)
  deep i := by simpa only [Nat.cast_one,one_mul] using (p.cost n i).1
  width i := by
    rw [Nat.cast_one,one_mul,←add_assoc]
    exact add_le_add_left (p.cost n i).2 _
  light _ := p.light pos n
  gap _ i j ne x hx y hy := by
    rw [←add_assoc]
    exact p.stop_gap n i j ne hx hy

theorem tape (pos : 0 ≤ a) (n k : ℕ) :
    Tape d n (a*n) k (k*(p.extra+tax d)) (p.restart n k).avg := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul,restart]
    have h : (Draw.unit A).avg = pure [] := funext Draw.avg_unit
    rw [h]
    exact .nil le_rfl
  | succ k ih =>
    have h : (p.restart n (k+1)).avg = join (p.stop n).avg (p.restart n k).avg := by
      rw [restart]
      exact funext (Draw.avg_append _ _)
    rw [h,Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ)*(p.extra+tax d)),Nat.add_comm]
    exact (p.stopped pos n).tape.concat ih

end Sep

theorem Tape.fixed (U : List A) (size : fee d U ≤ c) :
    Tape d n a 0 c (pure U) := by
  let S : Slot d n a 0 c := {
    X := Unit
    w := fun _ => 1
    nn := fun _ => zero_le_one
    total := by simp
    word := fun _ => U
    single := Nat.zero_le _
    extra := (fee_nn d U).trans size
    deep := fun _ => by simpa using loss_nn d U
    width := fun _ => by simpa using size
    light := fun h => (Nat.zero_ne_one h).elim
    gap := fun h => (Nat.zero_ne_one h).elim }
  have eq : S.mean = pure U := by
    funext g
    simp [S,Slot.mean,pure]
  exact eq ▸ S.tape

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Nonempty X] (ν : Measure X) [IsProbabilityMeasure ν]

theorem Tape.aux (P : X → List A) (size : ∀ i, fee d (P i) ≤ c) :
    Tape d n a 0 c (expect ν P) := by
  let S : Slot d n a 0 c := {
    X := X
    w := fun i => ν.real {i}
    nn := fun _ => measureReal_nonneg
    total := by simp
    word := P
    single := Nat.zero_le _
    extra := (fee_nn d _).trans (size (Classical.arbitrary _))
    deep := fun i => by simpa using loss_nn d (P i)
    width := fun i => by simpa using size i
    light := fun h => (Nat.zero_ne_one h).elim
    gap := fun h => (Nat.zero_ne_one h).elim }
  exact S.tape

theorem Tape.mix {Q : X → Test A} (good : ∀ i, Tape d n a k c (Q i)) :
    Tape d n a k (tax d+c) (fun g => ∑ i, ν.real {i} * Q i g) := by
  let S : Slot d n a 0 (tax d) := {
    X := X
    w := fun i => ν.real {i}
    nn := fun _ => measureReal_nonneg
    total := by simp
    word := fun _ => []
    single := Nat.zero_le _
    extra := tax_nn d
    deep := fun _ => by simp [empty d]
    width := fun _ => by simp [fee,empty d]
    light := fun h => (Nat.zero_ne_one h).elim
    gap := fun h => (Nat.zero_ne_one h).elim }
  have eq : S.follow Q = (fun g => ∑ i, ν.real {i} * Q i g) := by
    funext g
    simp only [Slot.follow,S,List.nil_append]
  have h := Tape.put S (tail := Q) good
  rwa [eq,Nat.zero_add] at h

end Split

end CutOverlaps.History.Sets
