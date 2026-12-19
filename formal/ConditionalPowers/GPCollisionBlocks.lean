import ConditionalPowers.GPCollisions
import ConditionalPowers.GPWords

/-! An exact finite collision inequality for concatenated GP words. -/

noncomputable section
namespace ConditionalPowers.GPCollisionBlocks

open Finset GaussianPins GPWords GPCollisions

def near (v : Circle) {n : ℕ} (x y : Word n) : ℝ :=
  mark (|value v x - value v y| ≤ 100)

def count (n : ℕ) (v : Circle) : ℝ := ∑ x : Word n, ∑ y : Word n, near v x y

/-- Four times the collision probability absorbs the shift loss. -/
def factor (n : ℕ) (v : Circle) : ℝ := 4 * count n v / ((169 : ℝ)^n)^2

theorem count_nonneg (n : ℕ) (v : Circle) : 0 ≤ count n v :=
  energy_nonneg (fun w : Word n => value v w)

theorem count_le (n : ℕ) (v : Circle) : count n v ≤ ((169 : ℝ)^n)^2 := by
  have h := energy_le (fun w : Word n => value v w)
  rw [GPWords.size,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

theorem factor_nonneg (n : ℕ) (v : Circle) : 0 ≤ factor n v :=
  div_nonneg (mul_nonneg (by norm_num) (count_nonneg n v)) (by positivity)

theorem factor_le (n : ℕ) (v : Circle) : factor n v ≤ 4 := by
  rw [factor,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (count_le n v) (by norm_num)

theorem word_sum (n m : ℕ) (f : Word (n+m) → ℝ) :
    (∑ x, f x) = ∑ x : Word n, ∑ u : Word m, f (Fin.append x u) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv (α:=Letter) n m) f,Fintype.sum_prod_type]
  rfl

theorem pair_sum (n m : ℕ) (f : Word (n+m) → Word (n+m) → ℝ) :
    (∑ x, ∑ y, f x y) =
    ∑ x : Word n, ∑ y : Word n, ∑ u : Word m, ∑ w : Word m,
      f (Fin.append x u) (Fin.append y w) := by
  rw [word_sum n m]
  apply sum_congr rfl
  intro x _
  have h (u : Word m) := word_sum n m (f (Fin.append x u))
  simp_rw [h]
  exact sum_comm

variable {n m : ℕ}

private theorem coarse (hm : 0 < m) (v : Circle) (x y : Word n) (u w : Word m)
    (h : |value v (Fin.append x u) - value v (Fin.append y w)| ≤ 100) :
    |value v x - value v y| ≤ 100 := by
  have big : 125 ≤ scale m := by
    obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [e,Nat.succ_eq_add_one,scale_add]
    change (125 : ℝ) ≤ scale j * (125^1)
    nlinarith [scale_one j]
  rw [value_append,value_append,abs_le] at h
  obtain ⟨ul,uu⟩ := abs_le.mp (value_bound (v * spin n) u)
  obtain ⟨wl,wu⟩ := abs_le.mp (value_bound (v * spin n) w)
  rw [abs_le]
  constructor
  · by_contra! hneg
    nlinarith [mul_lt_mul_of_pos_left hneg (scale_pos m)]
  · by_contra! hpos
    nlinarith [mul_lt_mul_of_pos_left hpos (scale_pos m)]

theorem fine (hm : 0 < m) (v : Circle) (x y : Word n) :
    (∑ u : Word m, ∑ w : Word m, near v (Fin.append x u) (Fin.append y w)) ≤
    near v x y * (4 * count m (v * spin n)) := by
  by_cases h : |value v x - value v y| ≤ 100
  · have eq (u w : Word m) :
        value v (Fin.append x u) - value v (Fin.append y w) =
        value (v * spin n) u - value (v * spin n) w + scale m * (value v x - value v y) := by
      rw [value_append,value_append]
      ring
    simp only [near,eq,yes h,one_mul]
    exact GPCollisions.shift (fun w : Word m => value (v * spin n) w)
      (scale m * (value v x - value v y))
  have zero (u w : Word m) : near v (Fin.append x u) (Fin.append y w) = 0 :=
    no (mt (coarse hm v x y u w) h)
  simp only [zero,sum_const_zero]
  rw [near,no h,zero_mul]

theorem count_add (n m : ℕ) (v : Circle) :
    count (n+m) v ≤ count n v * (4 * count m (v * spin n)) := by
  by_cases hm : m = 0
  · have zero (w : Circle) : count 0 w = 1 := by
      have hz (x y : Word 0) : near w x y = 1 :=
        yes (by rw [Subsingleton.elim x y]; simp)
      simp only [count,hz,sum_const,card_univ,GPWords.size,pow_zero,one_smul]
    rw [hm,Nat.add_zero,zero]
    linarith [count_nonneg n v]
  change (∑ x : Word (n+m), ∑ y, near v x y) ≤ _
  rw [pair_sum n m]
  calc
    _ ≤ ∑ x : Word n, ∑ y : Word n, near v x y * (4 * count m (v * spin n)) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => fine (Nat.pos_of_ne_zero hm) v x y
    _ = _ := by simp only [count,sum_mul]

theorem factor_add (n m : ℕ) (v : Circle) :
    factor (n+m) v ≤ factor n v * factor m (v * spin n) := by
  unfold factor
  rw [pow_add,mul_pow]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (count_add n m v) (show (0 : ℝ) ≤ 4 by norm_num)) (by positivity)).trans_eq ?_
  ring

end ConditionalPowers.GPCollisionBlocks
