module

public import PriceMerge.Coefficients

/-!
# Transport with the actual sizes of the merged coefficients

For a fixed D, let the vacancy run through D, setting the coefficient
to zero outside D. A merge compares adjacent terms of this sequence.
The errors along a run are paid for by a single sum over D. Keeping
these errors individually will give a quadratic loss at each induction
step in place of the bound obtained by counting all subsets.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Merge

open Finset Fin.CommRing

variable {m : ℕ} [NeZero m]

/-- The entry at i corresponds to placing all sites of D except i. -/
def slice (y : Sites m → ℝ) (D : Sites m) (i : Fin m) : ℝ :=
  if i ∈ D then y (D.erase i) else 0

def errorAt (y : Sites m → ℝ) (D : Sites m) (i : Fin m) : ℝ :=
  if i ∈ D then |read y i (D.erase i)| else 0

def errorSum (y : Sites m → ℝ) (D : Sites m) : ℝ :=
  ∑ i, errorAt y D i

theorem errorAt_nonneg (y : Sites m → ℝ) (D : Sites m) (i : Fin m) :
    0 ≤ errorAt y D i := by
  unfold errorAt
  split
  · exact abs_nonneg _
  exact le_rfl

theorem errorSum_nonneg (y : Sites m → ℝ) (D : Sites m) : 0 ≤ errorSum y D :=
  sum_nonneg fun i _ => errorAt_nonneg y D i

theorem slice_edge (hm : 1 < m) (y : Sites m → ℝ) {D : Sites m} {i : Fin m} (hi : i ∈ D) :
    |slice y D i + slice y D (i+1)| = errorAt y D i := by
  have hne : i+1 ≠ i := by
    intro he
    have hz := congrArg Fin.val (add_eq_left.mp he)
    rw [Fin.val_one',Nat.mod_eq_of_lt hm,Fin.val_zero] at hz
    exact Nat.one_ne_zero hz
  have he : move i (D.erase i) = D.erase (i+1) := by
    rw [move,erase_right_comm,insert_erase (mem_erase.mpr ⟨hne.symm,hi⟩)]
  by_cases hb : i+1 ∈ D <;> simp [slice,errorAt,hi,read,hne,he,hb]

theorem slice_proper (hm : 1 < m) (y : Sites m → ℝ) {D : Sites m} (hd : D ≠ univ)
    (a : Fin m) : |slice y D a| ≤ errorSum y D := by
  obtain ⟨b,hb⟩ := not_forall.mp (mt eq_univ_of_forall hd)
  refine to_zero (fun i => |slice y D i|) _ (errorAt_nonneg y D) ?_
    (b := b) (by simp [slice,hb]) a
  intro i
  by_cases hi : i ∈ D
  · rw [← slice_edge hm y hi]
    exact (abs_sub (slice y D i + slice y D (i+1)) (slice y D (i+1))).trans'
      (by rw [add_sub_cancel_right])
  simp only [slice,ite_eq_right hi,abs_zero]
  exact add_nonneg (errorAt_nonneg y D i) (abs_nonneg _)

end PhasePrices.Merge
