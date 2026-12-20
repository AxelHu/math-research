import RealMultipliers.Exchange

/-! One adjacent change of order in the proof means moving the block v past
one copy of f. The argument also handles arbitrary many successive moves. -/
namespace RealMultipliers.Blocks

variable {α : Type*} {a k n j : ℕ}

/-- At least k letters of the repeated period remain on both sides. -/
theorem period_change (f v : List α) (h : k ≤ f.length * a) :
    Matched k (copies f a ++ v ++ copies f (a+1))
      (copies f (a+1) ++ v ++ copies f a) ∧
    Swaps (f.length * v.length) (copies f a ++ v ++ copies f (a+1))
      (copies f (a+1) ++ v ++ copies f a) := by
  have hc : k ≤ (copies f a).length := by rwa [copies_length]
  have ha : ((copies f a ++ v) ++ copies f a).take k = (copies f a).take k := by
    rw [List.append_assoc, List.take_append_of_le_length hc]
  have he : f ++ copies f a = copies f (a+1) := rfl
  have hb : (f ++ copies f a).take k = (copies f a).take k := by
    rw [he, copies_succ, List.take_append_of_le_length hc]
  constructor
  · have hs := commute_with_tail (copies f a ++ v) f (copies f a) hc ha hb
    rw [List.append_assoc (copies f a ++ v), he, ← List.append_assoc f, he] at hs
    exact hs
  · have hs := (Swaps.commute v f).context (copies f a) (copies f a)
    rw [Nat.mul_comm] at hs
    have hx : copies f a ++ f = copies f (a+1) := (copies_succ f a).symm
    rw [← List.append_assoc (copies f a) v, List.append_assoc (copies f a ++ v),
      he, ← List.append_assoc (copies f a) f, hx] at hs
    exact hs

/-- j counts periods moved from the right of v to the left. -/
def shifted (f v : List α) (a n j : ℕ) : List α :=
  copies f (a+j) ++ v ++ copies f (a+(n-j))

theorem shifted_ends (f v : List α) (a n j : ℕ) :
    ∃ u, shifted f v a n j = copies f a ++ u ++ copies f a := by
  refine ⟨copies f j ++ v ++ copies f (n-j), ?_⟩
  unfold shifted
  rw [copies_add, Nat.add_comm a (n-j), copies_add]
  simp only [List.append_assoc]

theorem shifted_step (f v : List α) (h : k ≤ f.length * a) (hj : j < n) :
    Matched k (shifted f v a n j) (shifted f v a n (j+1)) ∧
    Swaps (f.length * v.length) (shifted f v a n j) (shifted f v a n (j+1)) := by
  obtain ⟨he, hs⟩ := period_change f v h
  let P := copies f j
  let Q := copies f (n - (j+1))
  have left : shifted f v a n j = P ++ (copies f a ++ v ++ copies f (a+1)) ++ Q := by
    unfold shifted P Q
    rw [Nat.add_comm a j, copies_add f j a,
      show a + (n-j) = a + 1 + (n - (j+1)) by omega, copies_add f (a+1)]
    simp only [List.append_assoc]
  have right : shifted f v a n (j+1) = P ++ (copies f (a+1) ++ v ++ copies f a) ++ Q := by
    unfold shifted P Q
    rw [show a + (j+1) = j + (a+1) by omega, copies_add f j (a+1), copies_add f a (n - (j+1))]
    simp only [List.append_assoc]
  rw [left, right]
  exact ⟨he.context _ _, hs.context _ _⟩

/-- n = 1 gives the pair of derivative slots and n = 2 the three coding blocks. -/
theorem aligned_periods (f v : List α) (h : k ≤ f.length * a) (hj : j ≤ n) :
    Matched k (shifted f v a n 0) (shifted f v a n j) ∧
    Swaps (j * (f.length * v.length)) (shifted f v a n 0) (shifted f v a n j) := by
  induction j with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨Matched.refl _ _, Swaps.refl _⟩
  | succ j ih =>
    obtain ⟨he, hs⟩ := ih (by omega)
    obtain ⟨he', hs'⟩ := shifted_step f v h (show j < n by omega)
    rw [Nat.succ_mul]
    exact ⟨he.trans he', hs.trans hs'⟩

end RealMultipliers.Blocks
