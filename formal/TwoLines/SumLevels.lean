import TwoLines.Horizontal

/-!
# Exact number of levels in every finite arithmetic sum
-/

namespace TwoLines

noncomputable section

open Set
open scoped Pointwise

def gridHeight (m j : ℕ) : ℝ := (2 * (j : ℝ) - m) * (Real.pi / 4)

theorem gridHeight_up (m j : ℕ) :
    gridHeight (m+1) (j+1) = gridHeight m j + Real.pi/4 := by
  unfold gridHeight
  push_cast
  ring

theorem gridHeight_down (m j : ℕ) :
    gridHeight (m+1) j = gridHeight m j + -(Real.pi/4) := by
  unfold gridHeight
  push_cast
  ring

theorem gridHeight_injective (m : ℕ) : Function.Injective (gridHeight m) := by
  intro i j he
  have h := mul_right_cancel₀ (by positivity : Real.pi / 4 ≠ 0) he
  exact_mod_cast (show (i : ℝ) = (j : ℝ) by linarith)

theorem levels_nsmul {K : Set ℂ} (hk : Complex.im '' K = {Real.pi/4, -(Real.pi/4)})
    (m : ℕ) (t : ℝ) :
    t ∈ Complex.im '' (m • K) ↔ ∃ j : ℕ, j ≤ m ∧ gridHeight m j = t := by
  induction m generalizing t with
  | zero =>
    simp [gridHeight, eq_comm]
  | succ m ih =>
    rw [succ_nsmul, im_add, hk]
    constructor
    · intro ht
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp ht
      obtain ⟨j, hj, rfl⟩ := (ih a).mp ha
      rcases hb with rfl | h
      · exact ⟨j+1, Nat.succ_le_succ hj, gridHeight_up m j⟩
      · exact ⟨j, Nat.le_succ_of_le hj, (gridHeight_down m j).trans
          (congrArg (gridHeight m j + ·) (show b = -(Real.pi/4) from h).symm)⟩
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero =>
        exact mem_add.mpr ⟨_, (ih _).mpr ⟨0, Nat.zero_le _, rfl⟩, _, Or.inr rfl,
          (gridHeight_down m 0).symm⟩
      | succ j =>
        exact mem_add.mpr ⟨_, (ih _).mpr ⟨j, Nat.le_of_succ_le_succ hj, rfl⟩, _, Or.inl rfl,
          (gridHeight_up m j).symm⟩

theorem level_range {K : Set ℂ} (hk : Complex.im '' K = {Real.pi/4, -(Real.pi/4)})
    (m : ℕ) : Complex.im '' (m • K) = Set.range (fun j : Fin (m+1) => gridHeight m j) := by
  ext t
  rw [levels_nsmul hk]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, Nat.lt_succ_of_le hj⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.val, Nat.le_of_lt_succ j.isLt, rfl⟩

theorem sum_level_count {N : ℕ} [NeZero N] {K : Set ℂ} (hK : K ⊆ box)
    (hi : invEq N K) (hne : K.Nonempty) (m : ℕ) :
    (Complex.im '' (m • K)).ncard = m+1 := by
  rw [level_range (two_levels hK hi hne)]
  have hinj : Function.Injective (fun j : Fin (m+1) => gridHeight m j) :=
    fun _ _ h => Fin.ext (gridHeight_injective m h)
  rw [Set.ncard_range_of_injective hinj, Nat.card_fin]

end
end TwoLines
