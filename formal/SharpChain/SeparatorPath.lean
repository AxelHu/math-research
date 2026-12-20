import SharpChain.SeparatorEdge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum

/-! A telescoping proof of the linear lower bound. At a low vertex
following a high one, the preceding edge charge is kept for the next
step. The parity bit records the extra loss on odd intervals. -/

noncomputable section
namespace SharpChain.Separation

private def credit (prev x c parity : ℝ) : ℝ :=
  if 2/5 ≤ x then 2/5 * (1-parity)
  else (if 2/5 ≤ prev then 34*c-1 else 1) + 2/5 * parity

private theorem advance {u x y f g p : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : ((2/5 ≤ x ∧ 2/5 ≤ y) ∨ (x < 2/5 ∧ y < 2/5)) → 1/10 ≤ g)
    (hh : 2/5 ≤ u → 2/5 ≤ y → 1/17 ≤ f+g) :
    1 + credit x y g (1-p) ≤ 34*g + credit u x f p := by
  by_cases hx : 2/5 ≤ x
  · by_cases hy : 2/5 ≤ y
    · simp only [credit, if_pos hx, if_pos hy]
      linarith only [hp', hs (Or.inl ⟨hx, hy⟩)]
    · simp only [credit, if_pos hx, if_neg hy]
      linarith
  · by_cases hy : 2/5 ≤ y
    · by_cases hu : 2/5 ≤ u
      · simp only [credit, if_neg hx, if_pos hy, if_pos hu]
        linarith only [hh hu hy]
      · simp only [credit, if_neg hx, if_pos hy, if_neg hu]
        linarith only [hg]
    · have hl := hs (Or.inr ⟨lt_of_not_ge hx, lt_of_not_ge hy⟩)
      by_cases hu : 2/5 ≤ u
      · simp only [credit, if_neg hx, if_neg hy, if_pos hu]
        linarith only [hl, hp, hf]
      · simp only [credit, if_neg hx, if_neg hy, if_neg hu]
        linarith only [hl, hp]

def edgeCost (x m : ℕ → ℝ) (i : ℕ) : ℝ :=
  cost (x i) (m i) (x (i+1)) (m (i+1))

private def bit (i : ℕ) : ℝ := (i % 2 : ℕ)

private theorem bit_flip (i : ℕ) : bit (i+1) = 1 - bit i := by
  have he : (i+1)%2 + i%2 = 1 := by omega
  unfold bit
  rw [eq_sub_iff_add_eq, ← Nat.cast_add, he, Nat.cast_one]

private def balance (x m : ℕ → ℝ) (i : ℕ) : ℝ :=
  credit (x (i-1)) (x i) (edgeCost x m (i-1)) (bit i)

variable {x m : ℕ → ℝ} {d : ℕ}

private theorem balance_step (hx : ∀ i, 0 ≤ x i)
    (h0 : x 0 = 0) (hd : x d = 0)
    (ht : ∀ j, 1 ≤ j → j+2 < d → ¬ Test (x j) (m j) (x (j+2)) (m (j+2)))
    {i : ℕ} (hi : i < d) :
    1 + balance x m (i+1) ≤ 34*edgeCost x m i + balance x m i := by
  unfold balance
  rw [Nat.add_sub_cancel, bit_flip]
  have hn (j : ℕ) : 0 ≤ edgeCost x m j := cost_nonneg (hx j) (hx _)
  refine advance (hn _) (hn _) (by unfold bit; exact Nat.cast_nonneg _)
    ?_ (fun h => cost_same h) ?_
  · unfold bit
    exact_mod_cast (show i%2 ≤ 1 by omega)
  intro hu hy
  have h1 : 1 ≤ i-1 := by
    by_contra! h
    rw [show i-1 = 0 by omega, h0] at hu
    norm_num at hu
  have h2 : i-1+2 < d := by
    by_contra! h
    rw [show i+1 = d by omega, hd] at hy
    norm_num at hy
  have hh := ht (i-1) h1 h2
  rw [show i-1+2 = i+1 by omega] at hh
  unfold edgeCost
  rw [show i-1+1 = i by omega]
  exact cost_two hu (hx i) hy hh

/-- A cut-free path pays a linear cost with a parity correction.
Only the internal tests are required. -/
theorem path_cost (hx : ∀ i, 0 ≤ x i)
    (h0 : x 0 = 0) (hd : x d = 0)
    (ht : ∀ j, 1 ≤ j → j+2 < d → ¬ Test (x j) (m j) (x (j+2)) (m (j+2))) :
    ((d : ℝ)-2)/34 + (↑(d%2) : ℝ)/85 ≤
      ∑ i ∈ Finset.range d, edgeCost x m i := by
  have H (n : ℕ) (h : n ≤ d) :
      (n : ℝ) + balance x m n ≤
        34 * ∑ i ∈ Finset.range n, edgeCost x m i + balance x m 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      linarith only [ih (by omega), balance_step hx h0 hd ht (show n < d by omega)]
  have hstart : balance x m 0 = 1 := by
    norm_num [balance, credit, h0, bit]
  have hend : -1 + 2/5 * bit d ≤ balance x m d := by
    have hf : 0 ≤ edgeCost x m (d-1) := cost_nonneg (hx _) (hx _)
    unfold balance credit
    rw [hd, if_neg (by norm_num : ¬ (2:ℝ)/5 ≤ 0)]
    split <;> linarith only [hf]
  unfold bit at hend
  linarith only [H d le_rfl, hstart, hend]

end SharpChain.Separation
