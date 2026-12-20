import SeparatedIndicators.Principle

/-! An explicit Green column for the box comparison. -/

noncomputable section
namespace SeparatedIndicators.Obstacle

def mode (t : ℝ) (i : ℕ) := 1-(t^2)^i
def denominator (t : ℝ) (n : ℕ) := (1-t^2)*mode t n

def green (t : ℝ) (n j i : ℕ) :=
  if i ≤ j then t^(j-i)*mode t i*mode t (n-j)/denominator t n
  else t^(i-j)*mode t j*mode t (n-i)/denominator t n

theorem mode_pos {t : ℝ} {n : ℕ} (ht : 0 < t) (hl : t < 1) (hn : 0 < n) :
    0 < mode t n := by
  have hq : t^2 < 1 := by
    linarith only [mul_pos (sub_pos.mpr hl) (add_pos zero_lt_one ht)]
  exact sub_pos.mpr (pow_lt_one₀ (sq_nonneg t) hq hn.ne')

theorem denominator_pos {t : ℝ} {n : ℕ} (ht : 0 < t) (hl : t < 1) (hn : 0 < n) :
    0 < denominator t n := by
  exact mul_pos (by linarith only [mul_pos (sub_pos.mpr hl) (add_pos zero_lt_one ht)])
    (mode_pos ht hl hn)

theorem left_green {i j : ℕ} (t : ℝ) (n : ℕ) (h : i ≤ j) :
    green t n j i = t^(j-i)*mode t i*mode t (n-j)/denominator t n := by
  simp [green,h]

theorem right_green {i j : ℕ} (t : ℝ) (n : ℕ) (h : j ≤ i) :
    green t n j i = t^(i-j)*mode t j*mode t (n-i)/denominator t n := by
  rcases h.eq_or_lt with h|h
  · subst i
    rw [left_green t n le_rfl]
  · simp [green,h.not_ge]

theorem green_zero (t : ℝ) (n j : ℕ) : green t n j 0 = 0 := by
  simp [green,mode]

theorem green_end {n j : ℕ} (t : ℝ) (hj : j ≤ n) : green t n j n = 0 := by
  rw [right_green t n hj]
  simp [mode]

theorem green_nonneg {t : ℝ} {n j i : ℕ}
    (ht : 0 < t) (hl : t < 1) (hi : 0 < i) (hu : i < n)
    (hj : 0 < j) (hv : j < n) : 0 ≤ green t n j i := by
  have hd := denominator_pos ht hl (hi.trans hu)
  have ha := mode_pos ht hl hi
  have hb := mode_pos ht hl hj
  have hc := mode_pos ht hl (Nat.sub_pos_of_lt hu)
  have he := mode_pos ht hl (Nat.sub_pos_of_lt hv)
  unfold green
  split <;> positivity

theorem row_left {i j : ℕ} (t : ℝ) (n : ℕ) (hi : 0 < i) (h : i < j) :
    row t (green t n j) i = 0 := by
  rw [row,left_green t n h.le,left_green t n (by omega),left_green t n (by omega)]
  rw [show j-(i-1) = j-i+1 by omega,show j-i = j-(i+1)+1 by omega]
  unfold mode
  rw [show (t^2)^i = (t^2)^(i-1)*t^2 by rw [← pow_succ,Nat.sub_add_cancel hi]]
  rw [pow_succ (t^2) i,show (t^2)^i = (t^2)^(i-1)*t^2 by
    rw [← pow_succ,Nat.sub_add_cancel hi]]
  ring

theorem row_right {n i j : ℕ} (t : ℝ) (hu : i < n) (h : j < i) :
    row t (green t n j) i = 0 := by
  rw [row,right_green t n h.le,right_green t n (by omega),right_green t n (by omega)]
  rw [show i+1-j = i-j+1 by omega,show i-j = i-1-j+1 by omega]
  unfold mode
  rw [show n-(i-1) = n-i+1 by omega,show n-i = n-(i+1)+1 by omega]
  ring

theorem row_center {n j : ℕ} {t : ℝ} (ht : 0 < t) (hl : t < 1)
    (hj : 0 < j) (hu : j < n) : row t (green t n j) j = 1 := by
  rw [row,left_green t n le_rfl,left_green t n (by omega),right_green t n (by omega)]
  rw [show j-(j-1) = 1 by omega,Nat.add_sub_cancel_left,Nat.sub_self]
  have hd := denominator_pos ht hl (hj.trans hu)
  field_simp
  unfold denominator mode
  rw [show (t^2)^n = (t^2)^j*(t^2)^(n-j) by rw [← pow_add,Nat.add_sub_of_le hu.le]]
  rw [show (t^2)^j = (t^2)^(j-1)*t^2 by rw [← pow_succ,Nat.sub_add_cancel hj],
      show n-j = n-(j+1)+1 by omega]
  ring

theorem row_green {n j i : ℕ} {t : ℝ} (ht : 0 < t) (hl : t < 1)
    (hi : 0 < i) (hu : i < n) :
    row t (green t n j) i = if i = j then 1 else 0 := by
  rcases lt_trichotomy i j with h|h|h
  · rw [if_neg h.ne,row_left t n hi h]
  · subst j
    rw [if_pos rfl,row_center ht hl hi hu]
  · rw [if_neg h.ne',row_right t hu h]

end SeparatedIndicators.Obstacle
