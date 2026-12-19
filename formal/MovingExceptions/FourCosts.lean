import MovingExceptions.RankBudget

/-! A numerical check of the refined bounds for four independent
one-dimensional classes of dimension 5/8 and two outputs. The input
is the quotient-price table. The script checks every possible
discard count, field dimension and rank consistent with that table. -/
namespace MovingExceptions.FourCosts

def linear (j : ℕ) : ℕ := 4 - (4-j)
def quadratic (j : ℕ) : ℕ := Nat.choose 6 2 - Nat.choose (4-j+2) 2
def forms (j : ℕ) : ℕ := Nat.choose 5 2 - Nat.choose (4-j+1) 2
def multiaffine (j : ℕ) : ℕ := 2^4 - 2^(4-j)

theorem scores :
    ⌈(5/2 : ℝ)⌉₊ = 3 ∧
    threshold (fun j : Fin 5 => 4 - j.val) (fun j => 5 * (j.val : ℝ) / 8) 4 2 = 3 := by
  have ceil5 : ⌈(5/2 : ℝ)⌉₊ = 3 := by
    have h := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 5/2 by norm_num)
    have h' := Nat.le_ceil (5/2 : ℝ)
    have he : 2 < ⌈(5/2 : ℝ)⌉₊ :=
      Nat.cast_lt (α := ℝ) |>.mp (by push_cast; linarith)
    have hl : ⌈(5/2 : ℝ)⌉₊ ≤ 3 := Nat.ceil_le.mpr (by norm_num)
    omega
  refine ⟨ceil5,le_antisymm ?_ ?_⟩
  · have h := threshold_lower.mp (le_refl (threshold (fun j : Fin 5 => 4 - j.val)
      (fun j => 5 * (j.val : ℝ) / 8) 4 2))
    have hc := h.2 3 (by norm_num)
    have he : ⌈5 * (((3 : Fin 5).val : ℝ)) / 8⌉₊ ≤ 2 := Nat.ceil_le.mpr (by norm_num)
    exact hc.trans ((Nat.add_le_add_left he _).trans (by decide))
  · refine ceil5.ge.trans ?_
    apply ceil_le_threshold (by norm_num)
    intro j
    fin_cases j <;> norm_num

theorem remainder :
    ProfileBound linear 4 2 2 ∧ ProfileBound quadratic 4 2 11 ∧
    ProfileBound forms 4 2 8 ∧ ProfileBound multiaffine 4 2 13 := by
  repeat' apply And.intro
  all_goals
    intro p hp
    interval_cases p <;> decide

def required (v c : ℕ) : Prop :=
  3 ≤ c * (v+c-2+1) ∧ RankBudget linear 2 v c 2 ∧ RankBudget quadratic 2 v c 10 ∧
    RankBudget forms 2 v c 8 ∧ RankBudget multiaffine 2 v c 13

theorem all_rank_costs (j : ℕ) (hj : j ≤ 4) (ha : 5 * (j : ℝ) / 8 ≤ 2) :
    required (4-j) (missing (5 * (j : ℝ) / 8)) := by
  have h3 : j ≤ 3 := by
    by_contra! h
    have he : j = 4 := by omega
    rw [he] at ha
    norm_num at ha
  have he : missing (5 * (j : ℝ) / 8) = if j ≤ 1 then 1 else 2 := by
    have hi : ⌈5 * (j : ℝ) / 8⌉₊ ≤ 2 := Nat.ceil_le.mpr (by norm_num; exact ha)
    unfold missing
    split
    · have hl : ⌈5 * (j : ℝ) / 8⌉₊ ≤ 1 := Nat.ceil_le.mpr (by
        interval_cases j <;> norm_num)
      omega
    · have hl : ¬ ⌈5 * (j : ℝ) / 8⌉₊ ≤ 1 := by
        rw [Nat.ceil_le]
        interval_cases j <;> norm_num
      omega
  rw [he]
  interval_cases j <;> norm_num [required]
  all_goals
    repeat' apply And.intro
    all_goals
      intro p hp
      have : p ≤ 1 := by omega
      interval_cases p <;> first | decide | omega

end MovingExceptions.FourCosts
