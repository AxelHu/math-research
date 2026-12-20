import AnalyticOverlaps.LimitEntropy

/-! Integer precisions in the last part of Section 9. Using three
residue classes is enough because 2^3 exceeds 7. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Real Filter
open scoped Classical Topology

def width (r : ℕ) := 2^r

def budget (a n r : ℕ) := a*n*width r

def scale (a n r : ℕ) := 2 ^ budget a n r

def low (c : ℝ) (t : ℕ) := ⌊c*(t : ℝ)⌋₊

def drop (e : ℕ → ℝ) (c : ℝ) (t : ℕ) := e (low c t) - e (t^7)

lemma high_index (t : ℕ) : ⌈(t : ℝ)^7⌉₊ = t^7 := by
  rw [← Nat.cast_pow, Nat.ceil_natCast]

variable {a n K r : ℕ} {c : ℝ}

lemma width_pos (r : ℕ) : 0 < width r := by unfold width; positivity

lemma budget_ge (ha : 1 ≤ a) (n r : ℕ) : n ≤ budget a n r := by
  have h := Nat.mul_le_mul_right n ha
  rw [one_mul] at h
  exact h.trans (Nat.le_mul_of_pos_right (a*n) (width_pos r))

lemma budget_ge_width (ha : 1 ≤ a) (hn : 1 ≤ n) (r : ℕ) : width r ≤ budget a n r :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hn)

lemma lengthRow_le (ha : K+1 ≤ a) (n k : ℕ) : lengthRow n K k ≤ a*n*k := by
  calc
    _ ≤ k*n + k*(K*n) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le k 1)) _
    _ = (K+1)*n*k := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n ha)

lemma lengthRow_ge (hn : 1 ≤ n) (K r : ℕ) : 1 ≤ lengthRow n K (width r) :=
  le_trans (Nat.mul_pos (width_pos r) hn) (Nat.le_add_right _ _)

lemma scale_pos (a n r : ℕ) : 0 < scale a n r := by unfold scale; positivity

lemma scale_ge_budget (a n r : ℕ) : budget a n r ≤ scale a n r :=
  Nat.lt_two_pow_self.le

lemma scale_ge (ha : 1 ≤ a) (n r : ℕ) : n ≤ scale a n r :=
  (budget_ge ha n r).trans (scale_ge_budget a n r)

lemma scale_shift (a n r s : ℕ) : scale a n (r+s) = scale a n r ^ (2^s) := by
  rw [scale, scale, ← pow_mul, budget, budget, width, width, pow_add, ← Nat.mul_assoc (a*n)]

lemma scale_mono (a n : ℕ) : Monotone (scale a n) := by
  apply monotone_nat_of_le_succ
  intro r
  rw [scale_shift]
  exact Nat.le_self_pow (by norm_num) _

lemma low_mono (hc : 0 ≤ c) : Monotone (low c) := by
  intro s t h
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hc)

lemma scale_atTop_length (ha : 1 ≤ a) (r : ℕ) :
    Tendsto (fun n => scale a n r) atTop atTop :=
  tendsto_atTop_mono (fun n => scale_ge ha n r) tendsto_id

lemma scale_atTop_level (ha : 1 ≤ a) (hn : 1 ≤ n) :
    Tendsto (scale a n) atTop atTop := by
  refine tendsto_atTop_mono (f := id) ?_ tendsto_id
  intro r
  exact Nat.lt_two_pow_self.le.trans ((budget_ge_width ha hn r).trans (scale_ge_budget a n r))

lemma low_atTop (hc : 0 < c) : Tendsto (low c) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

lemma three_steps (ha : 1 ≤ a) (hc : 0 ≤ c) (h : 1 ≤ c*n) (r : ℕ) :
    scale a n r ^ 7 ≤ low c (scale a n (r+3)) := by
  rw [scale_shift]
  apply Nat.le_floor
  have hct := h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (scale_ge ha n r)) hc)
  simp only [Nat.cast_pow]
  convert mul_le_mul_of_nonneg_right hct (by positivity : 0 ≤ (scale a n r : ℝ)^7) using 1
  · ring
  · norm_num
    ring

end AnalyticOverlaps.Limit
