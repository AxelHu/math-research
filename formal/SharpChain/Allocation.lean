import SharpChain.BudgetExact

/-! Joint rank and total support constraints. A numerical allocation is
indexed by its start, end, number of points and score. -/

noncomputable section
namespace SharpChain.Profile

open SharpChain.Separation

/-- The two independent thresholds permit low capacities when the
global point budget is large enough. -/
structure Settings (k q : ℕ) : Prop where
  large : 9600 ≤ k
  order : k ≤ q
  bound : 1/(k:ℝ) + ((k:ℝ)+42) * pointCost q ≤ 1/9600

variable {k q d i j c : ℕ} {W : ℕ → ℕ} {s : ℝ}

theorem Settings.equal (hk : 19221 ≤ k) : Settings k k := by
  refine ⟨by omega,le_rfl,?_⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h : 1/(k:ℝ) = ((k:ℝ)+1)*pointCost k := by
    unfold pointCost
    field_simp
  rw [h]
  have ha := loss_small hk
  unfold stepLoss at ha
  linarith only [ha]

theorem Settings.unequal : Settings 10000 50000 := by
  exact ⟨by decide, by decide, by norm_num [pointCost]⟩

theorem Settings.small (h : Settings k q) : 42 * pointCost q ≤ 1/9600 := by
  have hn : (0:ℝ) ≤ 1/(k:ℝ) := by positivity
  linarith only [h.bound,hn,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (cost_nonneg q)]

/-- The cost of the path with the least possible number of planes and
the same number of points on each of its two-step pieces. -/
def baseCost (k d : ℕ) : ℕ := singleCount d * k + 42 * (d%2)

theorem base_mono (h : k ≤ q) (d : ℕ) : baseCost k d ≤ baseCost q d :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _

theorem base_two (k d : ℕ) (hd : d = 0 ∨ 2 ≤ d) :
    baseCost k (d+2) = baseCost k d + k := by
  unfold baseCost singleCount
  rw [show (d+2)/2-(d+2)%2 = d/2-d%2+1 by omega,
      show (d+2)%2 = d%2 by omega, Nat.add_mul, Nat.one_mul]
  omega

theorem base_three (hq : 42 ≤ q) (d : ℕ) (hd : d = 0 ∨ 2 ≤ d) :
    baseCost q d + 42 ≤ baseCost q (d+3) := by
  unfold baseCost singleCount
  by_cases he : d%2 = 0
  · rw [show (d+3)/2-(d+3)%2 = d/2-d%2 by omega, show (d+3)%2 = 1 by omega,he]
  rw [show (d+3)/2-(d+3)%2 = d/2-d%2+3 by omega, show (d+3)%2 = 0 by omega,
    show d%2 = 1 by omega, Nat.add_mul]
  omega

/-- Widths use absolute rank indices even inside a subinterval. -/
inductive Allocation (W : ℕ → ℕ) (k i : ℕ) : ℕ → ℕ → ℝ → Prop
  | empty : Allocation W k i i 0 0
  | two {j c s m} : Allocation W k i j c s → k ≤ m → m ≤ W (j+1) →
      Allocation W k i (j+2) (c+m) (s+unitValue m)
  | three {j c s} : Allocation W k i j c s →
      Allocation W k i (j+3) (c+42) (s+200/189)

theorem Allocation.append {l m : ℕ} {t : ℝ} (h : Allocation W k i j c s)
    (g : Allocation W k j l m t) : Allocation W k i l (c+m) (s+t) := by
  induction g with
  | empty => simpa using h
  | two _ ha hb ih =>
    rw [← Nat.add_assoc, ← add_assoc]
    exact .two ih ha hb
  | three _ ih =>
    rw [← Nat.add_assoc, ← add_assoc]
    exact .three ih

theorem Allocation.span (h : Allocation W k i j c s) : j = i ∨ i+2 ≤ j := by
  induction h <;> omega

/-- A feasible path of minimum plane count. -/
theorem base_allocation (hw : ∀ l, k ≤ W l) (i d : ℕ) (hd : 2 ≤ d) :
    Allocation W k i (i+d) (baseCost k d)
      (Path.sharp d - (singleCount d:ℝ)/k) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _|_|_|_|m
    · omega
    · omega
    · have h := Allocation.two (Allocation.empty (W := W) (k := k) (i := i))
        le_rfl (hw (i+1))
      norm_num [Path.sharp,singleCount,baseCost,unitValue] at h ⊢
      exact h
    · have h := Allocation.three (Allocation.empty (W := W) (k := k) (i := i))
      norm_num [Path.sharp,singleCount,baseCost] at h ⊢
      exact h
    have h := Allocation.two (ih (m+2) (by omega) (by omega)) le_rfl (hw (i+(m+2)+1))
    change Allocation W k i (i+(m+2)+2) (baseCost k (m+2+2))
      (Path.sharp (m+2+2) - (singleCount (m+2+2):ℝ)/k)
    rw [base_two k (m+2) (by omega), sharp_add_two (m+2),
      count_add_two (m+2) (by omega),Nat.cast_add,Nat.cast_one]
    convert h using 1
    unfold unitValue
    ring

end SharpChain.Profile
