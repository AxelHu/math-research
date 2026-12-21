import CutOverlaps.NarrowResult

/-! The zero and one-third translated grids suffice
to contain an interval of length one quarter of a grid
period. The strict endpoint keeps half-open cells valid. -/

noncomputable section
open Set
namespace CutOverlaps.Dictionary.Narrow
open Phase

theorem residue (n : ℕ) : (2:ℤ)^n % 3 = 1 ∨ (2:ℤ)^n % 3 = 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

theorem gap (n : ℕ) (u v : ℤ) :
    ¬ (|(u:ℝ) - ((v:ℝ) + (2:ℝ)^n/3)| ≤ 1/4) := by
  intro close
  obtain ⟨low,high⟩ := abs_le.mp close
  have l : -1 < (3:ℝ)*u - (3*v+(2:ℝ)^n) := by linarith only [low]
  have h : (3:ℝ)*u - (3*v+(2:ℝ)^n) < 1 := by linarith only [high]
  have left : -1 < (3:ℤ)*u - (3*v+2^n) := by exact_mod_cast l
  have right : (3:ℤ)*u - (3*v+2^n) < 1 := by exact_mod_cast h
  have := residue n
  omega

theorem endpoint (n : ℕ) (θ a : ℝ)
    (diff : digit n (-θ) a ≠ digit n (-θ) (a+size n)) :
    ∃ j : ℤ, (j:ℝ) + (2:ℝ)^n*θ ∈ Icc ((2:ℝ)^n*a) ((2:ℝ)^n*a + 1/4) := by
  have form (x : ℝ) : digit n (-θ) x = ⌊(2:ℝ)^n*(x-θ)⌋ := by
    rw [digit,period,Components.tolerance_nat,one_div,inv_pow,div_inv_eq_mul,
      mul_comm,sub_eq_add_neg]
  have size_eq : (2:ℝ)^n*size n = 1/4 := by
    rw [size,period,Components.tolerance_nat,←mul_div_assoc,←mul_pow]
    norm_num
  have p : 0 < size n := div_pos (period_pos n) (by norm_num)
  have lt := lt_of_le_of_ne (digit_mono n (-θ) (le_add_of_nonneg_right p.le)) diff
  let j := digit n (-θ) (a+size n)
  have low : (digit n (-θ) a:ℝ)+1 ≤ j := by
    exact_mod_cast (show digit n (-θ) a + 1 ≤ j from lt)
  have sub : (2:ℝ)^n*(a-θ) < (digit n (-θ) a:ℝ)+1 := by
    rw [form]
    exact Int.lt_floor_add_one _
  have top : (j:ℝ) ≤ (2:ℝ)^n*(a+size n-θ) := by
    rw [show j = _ from form (a+size n)]
    exact Int.floor_le _
  exact ⟨j,by linarith only [low,sub],by linarith only [top,size_eq]⟩

end CutOverlaps.Dictionary.Narrow
