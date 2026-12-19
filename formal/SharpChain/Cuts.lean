import SharpChain.Profiles
import SharpChain.Levels

noncomputable section

namespace SharpChain

open scoped Classical

variable {α : Type*} {V : Finset α} {r : α → ℕ} {w : α → ℝ} {i : ℕ} {a b : ℝ}

/-- Number of heavy vertices in a given rank. -/
def cut (V : Finset α) (r : α → ℕ) (w : α → ℝ) (i : ℕ) (a : ℝ) : ℕ :=
  (slice V r w i a).card

theorem slice_eq (V : Finset α) (r : α → ℕ) (w : α → ℝ) (i : ℕ) (a : ℝ) :
    slice V r w i a = (level V r i).filter (fun x => a ≤ w x) := by
  ext x
  simp [level, slice, and_assoc]

theorem cut_eq (V : Finset α) (r : α → ℕ) (w : α → ℝ) (i : ℕ) (a : ℝ) :
    (cut V r w i a : ℝ) = ∑ x ∈ level V r i, cell (a ≤ w x) := by
  rw [cut, slice_eq, ← Finset.sum_boole]
  rfl

theorem cut_mono (V : Finset α) (r : α → ℕ) (w : α → ℝ) (i : ℕ)
    (h : a ≤ b) : cut V r w i b ≤ cut V r w i a := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hv, hi, hw⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hv, hi, h.trans hw⟩

theorem cut_inter (V : Finset α) (r : α → ℕ) (w : α → ℝ) (i : ℕ) (a b : ℝ) :
    min (cut V r w i a : ℝ) (cut V r w i b : ℝ) =
      ∑ x ∈ level V r i, cell (a ≤ w x) * cell (b ≤ w x) := by
  rcases le_total a b with h|h
  · rw [min_eq_right (Nat.cast_le.mpr (cut_mono V r w i h)), cut_eq]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hw : b ≤ w x
    · simp [cell, h.trans hw, hw]
    · simp [cell, hw]
  · rw [min_eq_left (Nat.cast_le.mpr (cut_mono V r w i h)), cut_eq]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hw : a ≤ w x
    · simp [cell, h.trans hw, hw]
    · simp [cell, hw]

variable {L : Mesh}

theorem area_eq (h : ∀ x ∈ V, w x ∈ L.points) (r : α → ℕ) (i : ℕ) :
    area L (cut V r w i) = levelMass V r w i := by
  unfold area levelMass
  simp only [cut_eq, L.sum]
  exact Finset.sum_congr rfl fun x hx => L.indicator (h x (mem_level.mp hx).1)

/-- The two thresholds on the same rank are nested. This is the diagonal
estimate for the profile transform. -/
theorem length_diagonal (h : ∀ x ∈ V, w x ∈ L.points) (r : α → ℕ) (i : ℕ) :
    length L (cut V r w i) ^ 2 ≤ levelSquare V r w i := by
  rw [length_sq]
  calc
    _ ≤ L.total (fun a => L.total (fun b =>
          min (cut V r w i a : ℝ) (cut V r w i b : ℝ))) :=
      L.mono fun _ _ => L.mono fun _ _ => kernel_le _ _
    _ = levelSquare V r w i := by
      simp only [cut_inter, L.sum, levelSquare]
      apply Finset.sum_congr rfl
      intro x hx
      rw [L.tensor, L.indicator (h x (mem_level.mp hx).1), pow_two]

/-- The coefficient is defined even on empty ranks. -/
def height (L : Mesh) (n : ℝ → ℕ) : ℝ := length L n / area L n

theorem height_times (L : Mesh) (n : ℝ → ℕ) :
    height L n * area L n = length L n := by
  by_cases hz : area L n = 0
  · have h := length_le L n
    rw [hz] at h
    rw [hz, mul_zero]
    nlinarith only [h, sq_nonneg (length L n)]
  · exact div_mul_cancel₀ _ hz

theorem height_bound (L : Mesh) (n : ℝ → ℕ) :
    0 ≤ height L n ∧ height L n ^ 2 ≤ 7/50 := by
  refine ⟨div_nonneg (Real.sqrt_nonneg _) (area_nonneg L n), ?_⟩
  by_cases hz : area L n = 0
  · norm_num [height, hz]
  · rw [height, div_pow, div_le_iff₀ (sq_pos_of_ne_zero hz), mul_comm (7/50 : ℝ)]
    exact length_le L n

theorem height_diag (h : ∀ x ∈ V, w x ∈ L.points) (r : α → ℕ) (i : ℕ) :
    (1 + height L (cut V r w i) ^ 2) * levelMass V r w i ^ 2 ≤
      levelMass V r w i ^ 2 + levelSquare V r w i := by
  rw [← area_eq h r i, add_mul, one_mul, ← mul_pow, height_times]
  exact add_le_add le_rfl (length_diagonal h r i)

end SharpChain
