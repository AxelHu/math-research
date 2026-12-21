import CutOverlaps.FrameWindow

/-! Change of law over overlapping future tests. An exact telescoping
identity gives one relative-entropy budget for each residue class. -/

noncomputable section
open Finset
open scoped Classical
namespace CutOverlaps.Dictionary.History

open MeasureTheory Cells Real
variable {F : Type*} {s : ℕ} (hs : 0 < s) (f : ℕ → F → ℝ)

/-- At date n, accumulate only the previously settled entries in
that residue class. Entry t is due at time t+s. -/
def bank {s : ℕ} (hs : 0 < s) (f : ℕ → F → ℝ) (n : ℕ) (x : F) : ℝ :=
  if s ≤ n then bank hs f (n-s) x + f (n-s) x else 0
termination_by n
decreasing_by omega

theorem early {n : ℕ} (h : n < s) (x : F) : bank hs f n x = 0 := by
  rw [bank,if_neg (not_le.mpr h)]

theorem deposit (n : ℕ) (x : F) : bank hs f (n+s) x = bank hs f n x + f n x := by
  rw [bank,if_pos (Nat.le_add_left _ _),Nat.add_sub_cancel]

theorem portfolio (N : ℕ) (x : F) :
    ∑ t ∈ range N, f t x = ∑ j ∈ range s, bank hs f (N+j) x := by
  have a : ∑ j ∈ range s, bank hs f j x = 0 :=
    sum_eq_zero fun j hj => early hs f (mem_range.mp hj) x
  have b : ∑ j ∈ range N, bank hs f (s+j) x =
      (∑ j ∈ range N, bank hs f j x) + ∑ j ∈ range N, f j x := by
    rw [←sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Nat.add_comm s,deposit]
  have e := sum_range_add (fun n => bank hs f n x) N s
  rw [Nat.add_comm N s,sum_range_add,a,b] at e
  linarith only [e]

variable [MeasurableSpace F] (D : ℕ → Cells F)

def adapted := ∀ t, ∀ x, ∀ y ∈ (D (t+s)).atPoint x, f t y = f t x

theorem observable (nest : ∀ t u, t ≤ u → (D u).refines (D t))
    (seen : adapted f D (s := s)) (n : ℕ) (x y : F) (hy : y ∈ (D n).atPoint x) :
    bank hs f n y = bank hs f n x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases le : s ≤ n
    · rw [bank,if_pos le]
      conv_rhs => rw [bank,if_pos le]
      have h := seen (n-s) x y (by rwa [Nat.sub_add_cancel le])
      rw [h,ih (n-s) (by omega) (nest _ _ (Nat.sub_le _ _) x hy)]
    rw [early hs f (lt_of_not_ge le),early hs f (lt_of_not_ge le)]

end CutOverlaps.Dictionary.History
