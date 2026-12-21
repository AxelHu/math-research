import AtomPerturbations.Triangular
import Mathlib.Tactic.NormNum

/-! Three equal reference atoms. These are algebraic tests on the
displayed response coefficients, independent of the expansion of X. -/

noncomputable section
namespace AtomPerturbations.Shape

/-- Product of the two unscaled gaps in the three-atom case. -/
def gapProduct (x : Shape 2) : ℝ := x.gap 0 * x.gap 1

theorem gapProduct_eq (x : Shape 2) :
    x.gapProduct = ((gapMoment x.gap 1)^2 - gapMoment x.gap 2) / 2 := by
  simp only [gapProduct, gapMoment, Fin.sum_univ_two]
  ring

/-- The constant and linear mass rows in the (product, z₂) coordinates. -/
def productRows : Rows := ⟨11/360, -3/16, 35/1296, -1159/4320⟩

theorem productRows_det : productRows.det = -2437/777600 := by
  norm_num [Rows.det, productRows]

/-- The signed tail coefficient in Section 5, specialized to m = 2, n ≥ 3. -/
def tripleTail (n : ℕ) : ℝ :=
  280 * (Nat.factorial (n-1) : ℝ) / Nat.factorial (6+n) + if n = 3 then 5/162 else 0

theorem tripleTail_pos (n : ℕ) : 0 < tripleTail n := by
  have h₁ : 0 < (Nat.factorial (n-1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h₂ : 0 < (Nat.factorial (6+n) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  unfold tripleTail
  split <;> positivity

/-- At indices one and two use both rows from Section 6. From index
three onward use only the constant mass coefficient, padding by zero. -/
def tripleRows (n : ℕ) : Rows :=
  if n = 1 then ⟨1/405, 22/81, 1/810, 17/54⟩
  else if n = 2 then ⟨-11/720, -3/16, -35/2592, -1159/4320⟩
  else ⟨0, tripleTail n, 0, 0⟩

/-- Changing from the product of the two gaps to their second power sum
alters only the lower-data term in the second row test. -/
theorem tripleRows_product (x : Shape 2) :
    productRows.apply (x.gapProduct, x.tail.power 2) =
      productRows.apply ((gapMoment x.gap 1)^2 / 2, 0) +
        (tripleRows 2).apply (x.data 2) := by
  rw [gapProduct_eq]
  norm_num [data, Tail.moment, tripleRows, productRows, Rows.apply, Prod.ext_iff]
  constructor <;> ring

theorem tripleRows_determinants :
    (tripleRows 1).det = 29/65610 ∧ (tripleRows 2).det = 2437/1555200 := by
  norm_num [tripleRows, Rows.det]

def tripleReadout (lower : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ) (x : Shape 2) : ℕ → ℝ × ℝ :=
  readout (fun j => (tripleRows j).apply) lower x.data

/-- For three equal atoms, these explicit tests preserve the first
different data index even with arbitrary common lower-data terms. -/
theorem triple_separation (lower : ℕ → (ℕ → ℝ × ℝ) → ℝ × ℝ)
    {x y : Shape 2} (h : ¬x.Matches y) :
    ∃ n, FirstDifference 1 x.data y.data n ∧
      FirstDifference 1 (tripleReadout lower x) (tripleReadout lower y) n := by
  obtain ⟨n, hn, _⟩ := first_data_difference h
  refine ⟨n, hn, first_rows_difference (A := tripleRows) ?_ ?_ lower hn⟩
  · intro j hj hj'
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · rw [tripleRows_determinants.1]
      norm_num
    · rw [tripleRows_determinants.2]
      norm_num
  · intro j hj
    left
    simpa only [tripleRows, if_neg (show j ≠ 1 by omega), if_neg (show j ≠ 2 by omega)]
      using (tripleTail_pos j).ne'

end AtomPerturbations.Shape
