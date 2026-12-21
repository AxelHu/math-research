import CutOverlaps.Report

/-! The target arrangement from the returns argument. An initial
report reveals every guard spelling and every coarse target label.
The successive reports append the actual full products observed at
the previous targets. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

namespace Cells

variable {Ω : Type*} [MeasurableSpace Ω]

def list (P : ℕ → Cells Ω) : ℕ → Cells Ω
  | 0 => byLabel (fun _ => ()) (by intro y; simp) ((Set.finite_univ).subset (subset_univ _))
  | k+1 => (list P k).pair (P k)

theorem mem_list {P : ℕ → Cells Ω} {k : ℕ} {x y : Ω} :
    y ∈ (list P k).atPoint x ↔ ∀ i < k, y ∈ (P i).atPoint x := by
  induction k with
  | zero => simp [list,byLabel]
  | succ k ih =>
    change (y ∈ (list P k).atPoint x ∧ y ∈ (P k).atPoint x) ↔ _
    rw [ih]
    exact Nat.forall_lt_succ_right.symm

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

def guard (n s j : ℕ) : Cells (Path A) :=
  byLabel (block (j*s+n) (s-n)) (cylinder_measurable _)
    ((Set.finite_univ).subset (subset_univ _))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem other_block {n b i s m : ℕ} {x y : Path A} (h : agreeOff n x y)
    (gap : b+m ≤ i*s ∨ i*s+n ≤ b) :
    block b m (shift (-((i:ℤ)*s)) y) = block b m (shift (-((i:ℤ)*s)) x) := by
  have sep : (b:ℤ) + m ≤ (i:ℤ)*s ∨ (i:ℤ)*s + n ≤ b := by exact_mod_cast gap
  funext u
  exact (h ((b:ℤ)+u.val + -((i:ℤ)*s)) (by omega)).symm

theorem guard_fixed {x y : Path A} {n s : ℕ} (h : agreeOff n x y) (hs : n ≤ s)
    (i j : ℕ) : shift (-((i:ℤ)*s)) y ∈ (guard (A := A) n s j).atPoint
      (shift (-((i:ℤ)*s)) x) := by
  apply other_block (b := j*s+n) (m := s-n) h
  rcases lt_or_ge j i with l|l
  · have e := Nat.mul_le_mul_right s l
    rw [Nat.succ_mul] at e
    omega
  · exact Or.inr (Nat.add_le_add_right (Nat.mul_le_mul_right s l) n)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
theorem target_fixed {x y : Path A} {n s : ℕ} (h : agreeOff n x y) (hs : n ≤ s)
    {i j : ℕ} (ne : i ≠ j) :
    block 0 n (shift ((j:ℤ)*s) (shift (-((i:ℤ)*s)) y)) =
      block 0 n (shift ((j:ℤ)*s) (shift (-((i:ℤ)*s)) x)) := by
  have gap : j*s+n ≤ i*s ∨ i*s+n ≤ j*s := by
    rcases lt_or_gt_of_ne ne with l|l
    · have e := Nat.mul_le_mul_right s l
      rw [Nat.succ_mul] at e
      omega
    · have e := Nat.mul_le_mul_right s l
      rw [Nat.succ_mul] at e
      omega
  have same : ∀ z : Path A, block 0 n (shift ((j:ℤ)*s) z) = block (j*s) n z := by
    intro z
    funext u
    simp [block,shift,add_comm]
  rw [same,same]
  exact other_block h gap

end Cells
end CutOverlaps
