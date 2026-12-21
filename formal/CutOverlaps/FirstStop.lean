import CutOverlaps.CrossedLevels

/-! Count rejected first hits among arbitrary finite selections of
levels. Completed levels may be chosen after seeing the word. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Continuations
open Phase

variable {φ : ℕ → ℝ} {β : ℝ} {j b u : ℕ}

def stop (φ : ℕ → ℝ) (β : ℝ) (u : ℕ) :=
  if h : ∃ j, φ j ≤ β*period u then Nat.find h else 0

theorem stopped (done : φ b ≤ β*period u) :
    stop φ β u ≤ b ∧ φ (stop φ β u) ≤ β*period u ∧
      ∀ i < stop φ β u, β*period u < φ i := by
  have ready : ∃ j, φ j ≤ β*period u := ⟨b,done⟩
  rw [stop,dif_pos ready]
  exact ⟨Nat.find_min' ready done,Nat.find_spec ready,fun _ hi => lt_of_not_ge (Nat.find_min ready hi)⟩

theorem first_crossing (start : β*period u < φ 0) (done : φ b ≤ β*period u) :
    ∃ j < b, stop φ β u = j+1 ∧ Cross φ β j u := by
  obtain ⟨le,small,first⟩ := stopped done
  cases h : stop φ β u with
  | zero => rw [h] at small; exact (start.not_ge small).elim
  | succ j =>
    have step := first j (by omega)
    rw [h] at small
    exact ⟨j,by omega,rfl,small,step⟩

variable {A : Type*} [MeasurableSpace A] (p : Process A) (a : ℕ) (κ : ℝ)

def failures (φ : ℕ → ℝ) (β : ℝ) (U : Finset ℕ) (x : Path A) :=
  U.filter fun u => ¬p.good a κ (block 0 (stop φ β u) x)

theorem failed_le (U : Finset ℕ) (start : ∀ u ∈ U, β*period u < φ 0)
    (done : ∀ u ∈ U, φ b ≤ β*period u) (x : Path A) :
    ((failures p a κ φ β U x).card:ℝ) ≤ wasted p a κ b φ β U x := by
  let F := fun j => if p.good a κ (block 0 (j+1) x) then ∅ else levels φ β j U
  have cover : failures p a κ φ β U x ⊆ (Finset.range b).biUnion F := by
    intro u hu
    obtain ⟨inU,bad⟩ := Finset.mem_filter.mp hu
    obtain ⟨j,small,h,hit⟩ := first_crossing (start u inU) (done u inU)
    rw [h] at bad
    refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr small,?_⟩
    rw [show F j = levels φ β j U from if_neg bad]
    exact Finset.mem_filter.mpr ⟨inU,hit⟩
  have bound := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  refine (Nat.cast_le (α := ℝ)).mpr bound |>.trans_eq ?_
  rw [Nat.cast_sum,wasted]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p.good a κ (block 0 (i+1) x) <;> simp [F,h]

end CutOverlaps.Continuations
