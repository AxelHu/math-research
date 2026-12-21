import JointRank.Flags

/-!
# Real thresholds and integer flags

Taking floors preserves each strict comparison with an integer layer.
The input rounding error is favorable for the lower bound. Output and
signed fee errors are kept separate.
-/

open Finset

noncomputable section

namespace JointRank

variable {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]

/-- Floor each width in the unscaled integer grid. -/
def grid (w : I → ℝ) (i : I) : ℕ := ⌊w i⌋₊

def realRemoved (w : I → ℝ) (x : ℝ) : Finset I := univ.filter (fun i => w i < x)

def realLost (w : I → ℝ) (x : ℝ) : ℕ := (realRemoved w x).card

def realRemaining (w : I → ℝ) (x : ℝ) : ℕ :=
  (univ.filter (fun i => x ≤ w i)).card

omit [Fintype I] in
theorem grid_le {w : I → ℝ} {N : ℕ} (hw : ∀ i, w i ≤ N) (i : I) : grid w i ≤ N :=
  Nat.floor_le_of_le (hw i)

theorem grid_removed {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (j : ℕ) :
    removed (grid w) j = realRemoved w j := by
  ext i
  simp [realRemoved, grid, Nat.floor_lt (hw i)]

theorem grid_lost {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (j : ℕ) :
    lost (grid w) j = realLost w j := by
  rw [lost, realLost, grid_removed hw]

theorem grid_remaining {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (j : ℕ) :
    remaining (grid w) j = realRemaining w j := by
  unfold remaining realRemaining
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, grid]
  simpa only [not_lt] using not_congr (Nat.floor_lt (n := j) (hw i))

/-- Rank identification at the integer thresholds only. -/
structure OnGrid (l : I → ℝ) (m : O → ℝ) (u : A → ℝ) (N : ℕ)
    (r B : Finset A → ℕ) : Prop where
  output : ∀ j : ℕ, 1 ≤ j → j ≤ N → r (realRemoved u j) = realLost m j
  joint : ∀ j : ℕ, 1 ≤ j → j ≤ N →
    B (realRemoved u j) = r (realRemoved u j) + realRemaining l j

theorem OnGrid.realizes {l : I → ℝ} {m : O → ℝ} {u : A → ℝ}
    {N : ℕ} {r B : Finset A → ℕ} (hr : OnGrid l m u N r B)
    (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, 0 ≤ m i) (hu : ∀ i, 0 ≤ u i) :
    Realizes (grid l) (grid m) (grid u) N r B := by
  constructor
  · intro j hj hjN
    rw [grid_removed hu, grid_lost hm, hr.output _ hj hjN]
  · intro j hj hjN
    rw [grid_removed hu, grid_remaining hl, hr.joint _ hj hjN]

/-- Paid real value at the specified real cut. -/
def realPaid (l : I → ℝ) (m : O → ℝ) (t : ℝ) (s u : A → ℝ) (L h : ℝ) : ℝ :=
  Fintype.card O * L - (∑ i, m i) + (t * h - ∑ i, max (h - l i) 0) +
    ∑ i, s i * u i

/-- Exact signed allowance for the grid rounding, before estimating it. -/
def rounding (m : O → ℝ) (s u : A → ℝ) : ℝ :=
  (∑ i, (m i - grid m i)) + ∑ i, s i * ((grid u i : ℝ) - u i)

/-- A uniform one-sided error. Only the negative part of the weights is charged. -/
def allowance (D : ℕ) (s : A → ℝ) : ℝ :=
  D + ∑ i, max (-s i) 0

theorem rounding_le (m : O → ℝ) (s : A → ℝ) {u : A → ℝ} (hu : ∀ i, 0 ≤ u i) :
    rounding m s u ≤ allowance (Fintype.card O) s := by
  apply add_le_add
  · calc
      _ ≤ ∑ _i : O, (1 : ℝ) := by
        apply sum_le_sum
        intro i _
        unfold grid
        linarith [Nat.lt_floor_add_one (m i)]
      _ = _ := by simp
  · apply sum_le_sum
    intro i _
    have hfloor : (grid u i : ℝ) ≤ u i := Nat.floor_le (hu i)
    have hceil : u i < (grid u i : ℝ) + 1 := Nat.lt_floor_add_one (u i)
    rcases le_total 0 (s i) with h | h
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr hfloor))
        (le_max_right _ _)
    · have ht : -1 ≤ (grid u i : ℝ) - u i := by linarith
      have hp := mul_le_mul_of_nonpos_left ht h
      exact le_trans (by simpa using hp : s i * ((grid u i : ℝ) - u i) ≤ -s i)
        (le_max_left _ _)

theorem grid_paid_le {l : I → ℝ} (m : O → ℝ) (t : ℝ) (s u : A → ℝ)
    (N : ℕ) (hl : ∀ i, 0 ≤ l i) :
    paid (grid l) (grid m) t s (grid u) N ≤
      realPaid l m t s u N (cut (grid l) t N) + rounding m s u := by
  let h := cut (grid l) t N
  have hg : (∑ i, max ((h : ℝ) - l i) 0) ≤ ∑ i, max ((h : ℝ) - grid l i) 0 := by
    exact sum_le_sum (fun i _ => max_le_max (sub_le_sub_left (Nat.floor_le (hl i)) _) le_rfl)
  rw [paid, total, gain_eq_score_cut, score, realPaid, rounding]
  simp_rw [mul_sub, sum_sub_distrib]
  dsimp only [h] at hg
  linarith

theorem grid_paid_le_uniform {l : I → ℝ} (m : O → ℝ) (t : ℝ) (s : A → ℝ)
    {u : A → ℝ} (N : ℕ) (hl : ∀ i, 0 ≤ l i) (hu : ∀ i, 0 ≤ u i) :
    paid (grid l) (grid m) t s (grid u) N ≤
      realPaid l m t s u N (cut (grid l) t N) + allowance (Fintype.card O) s :=
  (grid_paid_le m t s u N hl).trans (add_le_add_right (rounding_le m s hu) _)

variable [DecidableEq A]

/-- Explicit integer cut and exact signed allowance for any admissible family. -/
theorem grid_min_bound {l : I → ℝ} {m : O → ℝ} (t : ℝ) (s : A → ℝ)
    {u : A → ℝ} {N : ℕ} {r B : Finset A → ℕ}
    (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, m i ∈ Set.Icc (0 : ℝ) N)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) N) (hr : OnGrid l m u N r B)
    {F : Finset (Finset A)} (hF : F.Nonempty)
    (hactive : ∀ j : ℕ, 1 ≤ j → j ≤ N → realRemoved u j ∈ F) :
    N * F.inf' hF (charge (Fintype.card I) t s r B) ≤
      realPaid l m t s u N (cut (grid l) t N) + rounding m s u := by
  have hmu := grid_le (w := m) (N := N) (fun i => (hm i).2)
  have huu := grid_le (w := u) (N := N) (fun i => (hu i).2)
  have hr' := hr.realizes hl (fun i => (hm i).1) (fun i => (hu i).1)
  refine (min_bound t s hmu huu hr' hF ?_).trans (grid_paid_le m t s u N hl)
  intro j hj hjN
  rw [grid_removed (fun i => (hu i).1)]
  exact hactive j hj hjN

omit [DecidableEq A] [Fintype O] in
/-- A genuine top layer stays at the top after rounding. -/
theorem grid_top {m : O → ℝ} {N : ℕ} (htop : ∃ i, (N : ℝ) ≤ m i) :
    ∃ i, N ≤ grid m i := by
  obtain ⟨i, hi⟩ := htop
  exact ⟨i, Nat.le_floor hi⟩

theorem grid_annular_bound {l : I → ℝ} {m : O → ℝ} (t : ℝ) (s : A → ℝ)
    {u : A → ℝ} {N : ℕ} {r B : Finset A → ℕ}
    (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, m i ∈ Set.Icc (0 : ℝ) N)
    (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) N) (hr : OnGrid l m u N r B)
    (hN : 1 ≤ N) (htop : ∃ i, (N : ℝ) ≤ m i) :
    ∃ hF : (annular (Fintype.card O) r).Nonempty,
      N * (annular (Fintype.card O) r).inf' hF (charge (Fintype.card I) t s r B) ≤
        realPaid l m t s u N (cut (grid l) t N) + rounding m s u := by
  have hmu := grid_le (w := m) (N := N) (fun i => (hm i).2)
  have huu := grid_le (w := u) (N := N) (fun i => (hu i).2)
  have hr' := hr.realizes hl (fun i => (hm i).1) (fun i => (hu i).1)
  exact ⟨annular_nonempty hr' hN (grid_top htop),
    (annular_bound_of_top t s hmu huu hr' hN (grid_top htop)).trans
      (grid_paid_le m t s u N hl)⟩

end JointRank
