import SharpChain.PathLocal

noncomputable section

namespace SharpChain

namespace Path

theorem descend {p a b c d e x y z w : ℝ}
    (ha : a^2 ≤ 7/50) (hb : b^2 ≤ 7/50) (hc : c^2 ≤ 7/50) (hd : d^2 ≤ 7/50)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    ∃ X Y Z W : ℝ, 0 ≤ X ∧ 0 ≤ Y ∧ 0 ≤ Z ∧ 0 ≤ W ∧
      (X = 0 ∨ Y = 0 ∨ Z = 0 ∨ W = 0) ∧
      four p a b c d e x y z w ≤ four p a b c d e X Y Z W := by
  obtain ⟨s, hs⟩ := variation p a b c d e x y z w
  have hstep (t : ℝ) (ht : 0 ≤ t*s) :
      four p a b c d e x y z w ≤ four p a b c d e (x+t) (y-2*t) (z+2*t) (w-t) := by
    rw [hs]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right ht)
      (mul_nonneg (sq_nonneg _) (curvature_pos ha hb hc hd))
  rcases le_total 0 s with h|h
  · let t := min (y/2) w
    have ht : 0 ≤ t := le_min (by linarith) hw
    have hu : t ≤ y/2 := min_le_left _ _
    have hv : t ≤ w := min_le_right _ _
    refine ⟨x+t, y-2*t, z+2*t, w-t, by linarith, by linarith, by linarith, by linarith,
      ?_, hstep t (mul_nonneg ht h)⟩
    rcases min_choice (y/2) w with h'|h'
    · right; left; unfold t; linarith
    · right; right; right; unfold t; linarith
  · let t := -min x (z/2)
    have ht : t ≤ 0 := neg_nonpos.mpr (le_min hx (by linarith))
    have hu : -x ≤ t := neg_le_neg (min_le_left _ _)
    have hv : -(z/2) ≤ t := neg_le_neg (min_le_right _ _)
    refine ⟨x+t, y-2*t, z+2*t, w-t, by linarith, by linarith, by linarith, by linarith,
      ?_, hstep t (mul_nonneg_of_nonpos_of_nonpos ht h)⟩
    rcases min_choice x (z/2) with h'|h'
    · left; unfold t; linarith
    · right; right; left; unfold t; linarith

/-- Score bound for a path of n internal vertices. The value at zero is a harmless
upper bound that keeps the two-step recurrence valid there as well. -/
def capacity (n : ℕ) : ℝ :=
  ((↑((n+1)/2) : ℝ)) + 11/189 * ↑((n+1)%2)

theorem cap_two (n : ℕ) : capacity (n+2) = capacity n + 1 := by
  unfold capacity
  rw [show (n+2+1)/2 = (n+1)/2+1 from by omega,
    show (n+2+1)%2 = (n+1)%2 from by omega, Nat.cast_add, Nat.cast_one]
  ring

theorem cap_step (n : ℕ) : capacity n + 11/189 ≤ capacity (n+1) := by
  have h : 189 * ((n+1)/2) + 11*((n+1)%2) + 11 ≤
      189 * ((n+1+1)/2) + 11*((n+1+1)%2) := by omega
  have h' : 189 * (↑((n+1)/2) : ℝ) + 11*↑((n+1)%2) + 11 ≤
      189 * (↑((n+1+1)/2) : ℝ) + 11*↑((n+1+1)%2) := by exact_mod_cast h
  unfold capacity
  linarith only [h']

theorem cap_mono (n : ℕ) : capacity n ≤ capacity (n+1) := by linarith [cap_step n]

theorem cap_three (n : ℕ) : capacity n + 200/189 ≤ capacity (n+3) := by
  rw [show n+3 = n+1+2 from rfl, cap_two]
  linarith [cap_step n]

end Path

end SharpChain
