import SharpChain.BudgetPoints

/-! Evaluation of the point budget at the balanced integer allocation.
Combining the two independent bounds gives the joint uniform estimate. -/

noncomputable section
namespace SharpChain.Profile

open SharpChain.Separation

def average (d n : ℕ) : ℕ := (n-42*(d%2))/singleCount d
def extra (d n : ℕ) : ℕ := (n-42*(d%2))%singleCount d

def budgetLoss (d n : ℕ) : ℝ :=
  (↑(singleCount d - extra d n):ℝ) / average d n +
  (extra d n : ℝ) / ((average d n : ℝ)+1)

variable {d n q t : ℕ}

theorem balanced_value (hd : 2 ≤ d) (hq : 0 < q) (ht : t ≤ singleCount d)
    (hn : n = singleCount d * q + t + 42 * (d%2)) :
    supportBound q d n = Path.sharp d -
      ((↑(singleCount d - t):ℝ)/q + (t:ℝ)/((q:ℝ)+1)) := by
  have h : (0:ℝ) < q := by exact_mod_cast hq
  rw [supportBound, linear_eq hd, Nat.cast_sub ht, hn]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, stepLoss, pointCost]
  field_simp
  ring

theorem budget_value (hd : 2 ≤ d) (hq : 19221 ≤ average d n) :
    supportBound (average d n) d n = Path.sharp d - budgetLoss d n := by
  have ha : 0 < singleCount d := by
    by_contra! h
    simp [average, Nat.eq_zero_of_le_zero h] at hq
  have hb : 42*(d%2) ≤ n := by
    by_contra! h
    simp [average,Nat.sub_eq_zero_of_le h.le] at hq
  refine balanced_value hd (show 0 < average d n by omega) (Nat.mod_lt _ ha).le ?_
  rw [average,extra,Nat.div_add_mod,Nat.sub_add_cancel hb]

open scoped Classical
variable {α : Type*} [Lattice α] [OrderBot α] [OrderTop α]
    {r : α → ℕ} {w : α → ℝ} {S : Finset α}

/-- No separate div/mod or divisibility hypotheses are required. -/
theorem balanced_support (hr : StrictMono r) (hw : ∀ x, 0 ≤ w x)
    (hd : 2 ≤ r ⊤-r ⊥) (hn : (internalSupport S w).card ≤ n)
    (hq : 19221 ≤ average (r ⊤-r ⊥) n) :
    ∃ K ⊆ S, LinearSet K ∧
      (∀ T ⊆ S, LinearSet T → ∑ x ∈ S \ K, w x ≤ ∑ x ∈ S \ T, w x) ∧
      (∑ x ∈ S \ K, w x)^2 ≤
        (Path.sharp (r ⊤-r ⊥) - budgetLoss (r ⊤-r ⊥) n) * crossMass S S w := by
  rw [← budget_value hd hq]
  exact total_support hr hw hq hd hn

/-- The simultaneous bound for a uniform rank width and a total budget. -/
theorem width_and_support {N : ℕ} (hr : StrictMono r) (hw : ∀ x, 0 ≤ w x)
    (hd : 2 ≤ r ⊤-r ⊥) (hn : (internalSupport S w).card ≤ n)
    (hq : 19221 ≤ average (r ⊤-r ⊥) n) (hN : 9600 ≤ N)
    (hl : ∀ i, 1 ≤ i → i < r ⊤ - r ⊥ →
      (positiveLevel S r w (r ⊥+i)).card ≤ N) :
    ∃ K ⊆ S, LinearSet K ∧
      (∀ T ⊆ S, LinearSet T → ∑ x ∈ S \ K, w x ≤ ∑ x ∈ S \ T, w x) ∧
      (∑ x ∈ S \ K, w x)^2 ≤
        (Path.sharp (r ⊤-r ⊥) -
        max (budgetLoss (r ⊤-r ⊥) n) ((singleCount (r ⊤-r ⊥) : ℝ)/N)) * crossMass S S w := by
  rcases le_total (budgetLoss (r ⊤-r ⊥) n) ((singleCount (r ⊤-r ⊥) : ℝ)/N) with h|h
  · rw [max_eq_right h]
    exact uniform_width hr hd hw hN hl
  rw [max_eq_left h]
  exact balanced_support hr hw hd hn hq

end SharpChain.Profile
