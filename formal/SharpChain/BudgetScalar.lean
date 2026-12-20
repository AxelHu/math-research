import SharpChain.ProfileWidth

/-! Discrete supporting lines for the total number of support points.
The lower threshold is the least integer q for which
(2q+43)/(q(q+1)) is at most 1/9600. -/

noncomputable section
namespace SharpChain.Profile

open SharpChain.Separation

def pointCost (q : ℕ) : ℝ := 1 / ((q : ℝ) * (q+1))

def stepLoss (q : ℕ) : ℝ := (2*(q:ℝ)+1) * pointCost q

def supportBound (q d n : ℕ) : ℝ :=
  linearBound (stepLoss q) d - (↑(d%2):ℝ) * (42 * pointCost q) + pointCost q * n

variable {q d n : ℕ}

theorem cost_nonneg (q : ℕ) : 0 ≤ pointCost q := by
  unfold pointCost
  positivity

theorem loss_nonneg (q : ℕ) : 0 ≤ stepLoss q :=
  mul_nonneg (by positivity) (cost_nonneg _)

theorem loss_small (hq : 19221 ≤ q) : stepLoss q + 42 * pointCost q ≤ 1/9600 := by
  have h : (19221:ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0:ℝ) < q := by linarith
  unfold stepLoss pointCost
  rw [← add_mul, mul_one_div]
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  linarith only [h,sq_nonneg ((q:ℝ)-19221)]

theorem loss_bound (hq : 19221 ≤ q) : stepLoss q ≤ 1/9600 := by
  linarith only [loss_small hq, cost_nonneg q]

theorem support_mono {m : ℕ} (h : n ≤ m) (q d : ℕ) :
    supportBound q d n ≤ supportBound q d m :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (cost_nonneg _))

theorem support_add (hq : 19221 ≤ q) (a b n m : ℕ) :
    supportBound q a n + supportBound q b m ≤ supportBound q (a+b) (n+m) := by
  have hl := linear_add (show stepLoss q ≤ 1/4 by linarith only [loss_bound hq]) a b
  have h : (↑((a+b)%2):ℝ) ≤ (↑(a%2):ℝ) + (↑(b%2):ℝ) := by
    exact_mod_cast (show (a+b)%2 ≤ a%2 + b%2 by omega)
  have he := mul_le_mul_of_nonneg_right h
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 42) (cost_nonneg q))
  unfold supportBound
  rw [Nat.cast_add]
  linarith only [hl,he]

theorem support_long (hq : 19221 ≤ q) (hd : 4 ≤ d) (n : ℕ) :
    Path.sharp d - (singleCount d : ℝ)/9600 ≤ supportBound q d n := by
  have h : (↑(d%2):ℝ) ≤ (singleCount d : ℝ) := by
    exact_mod_cast (show d%2 ≤ singleCount d by unfold singleCount; omega)
  have ha := mul_le_mul_of_nonneg_left (loss_small hq)
    (Nat.cast_nonneg (α := ℝ) (singleCount d))
  have hb := mul_le_mul_of_nonneg_right h
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 42) (cost_nonneg q))
  have hc := mul_nonneg (cost_nonneg q) (Nat.cast_nonneg (α := ℝ) n)
  rw [supportBound,linear_eq (by omega)]
  linarith only [ha,hb,hc]

theorem support_three_small (hq : 19221 ≤ q) (n : ℕ) :
    128/121 ≤ supportBound q 3 n := by
  have hc := mul_nonneg (cost_nonneg q) (Nat.cast_nonneg (α := ℝ) n)
  rw [supportBound,linear_three]
  norm_num only [Nat.reduceMod,Nat.cast_one]
  linarith only [loss_small hq,loss_nonneg q,hc]

theorem support_three (hn : 42 ≤ n) (q : ℕ) :
    200/189 ≤ supportBound q 3 n := by
  have hc := mul_le_mul_of_nonneg_left
    (show (42:ℝ) ≤ n by exact_mod_cast hn) (cost_nonneg q)
  rw [supportBound,linear_three]
  norm_num only [Nat.reduceMod,Nat.cast_one]
  linarith only [hc]

/-- The best integer supporting line touches at q and q+1. -/
theorem support_two (hq : 19221 ≤ q) (n : ℕ) :
    1 - 1 / (↑(max 1 n):ℝ) ≤ supportBound q 2 n := by
  rw [supportBound,linear_two]
  norm_num only [Nat.reduceMod,Nat.cast_zero,zero_mul,sub_zero]
  by_cases hn : n = 0
  · subst n
    norm_num
    linarith only [loss_bound hq]
  rw [max_eq_right (show 1 ≤ n by omega)]
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 ≤ ((n:ℝ)-q) * (n-q-1) := by
    rcases le_or_gt n q with h|h
    · have h' : (n:ℝ) ≤ q := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have h' : (q:ℝ)+1 ≤ n := by exact_mod_cast h
    exact mul_nonneg (by linarith) (by linarith)
  unfold stepLoss pointCost
  field_simp
  linarith only [hs]

theorem support_pos (hq : 19221 ≤ q) (hd : 2 ≤ d) (n : ℕ) :
    0 < supportBound q d n := by
  by_cases h : d = 2
  · subst d
    have hc := mul_nonneg (cost_nonneg q) (Nat.cast_nonneg (α := ℝ) n)
    rw [supportBound,linear_two]
    norm_num only [Nat.reduceMod,Nat.cast_zero,zero_mul,sub_zero]
    linarith only [hc,loss_bound hq]
  by_cases h' : d = 3
  · subst d
    exact lt_of_lt_of_le (by norm_num) (support_three_small hq n)
  refine lt_of_lt_of_le ?_ (support_long hq (by omega : 4 ≤ d) n)
  have ht : (1:ℝ) ≤ (↑(d/2):ℝ) := by exact_mod_cast (show 1 ≤ d/2 by omega)
  have hs : (singleCount d : ℝ) ≤ (↑(d/2):ℝ) := by
    exact_mod_cast (show singleCount d ≤ d/2 by unfold singleCount; omega)
  unfold Path.sharp
  linarith only [ht,hs,Nat.cast_nonneg (α := ℝ) (d%2)]

end SharpChain.Profile
