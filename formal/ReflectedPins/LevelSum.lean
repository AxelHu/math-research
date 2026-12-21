import ReflectedPins.SuffixOrder

/-! Elementary discrete layer bounds by differencing the square of the positive part. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Threshold

theorem ramp_step (y : ℝ) :
    2*max y 0 ≤ (max (y+1) 0)^2-(max y 0)^2 ∧
    (max (y+1) 0)^2-(max y 0)^2 ≤ 2*max y 0+1 := by
  rcases le_total 0 y with h|h
  · rw [max_eq_left h,max_eq_left (by linarith : 0 ≤ y+1)]
    constructor <;> linarith
  rw [max_eq_right h]
  rcases le_total 0 (y+1) with hh|hh
  · rw [max_eq_left hh]
    constructor <;> nlinarith only [sq_nonneg (y+1),
      mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ y+2 by linarith only [hh])]
  · rw [max_eq_right hh]
    norm_num

theorem ramps (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    let F := ∑ j ∈ range m, max ((j:ℝ)-x) 0
    2*F ≤ (max (m-x) 0)^2 ∧ (max (m-x) 0)^2 ≤ 2*F+m := by
  induction m with
  | zero =>
    simp only [sum_range_zero,Nat.cast_zero,zero_sub,max_eq_right (neg_nonpos.mpr hx)]
    norm_num
  | succ m ih =>
    have hh := ramp_step (m-x)
    dsimp only at ih ⊢
    rw [sum_range_succ,Nat.cast_succ,show (m:ℝ)+1-x=m-x+1 by ring]
    exact ⟨by linarith only [ih.1,hh.1],by linarith only [ih.2,hh.2]⟩

def quota (m : ℕ) := ⌈3*(m:ℝ)/4⌉₊

theorem quota_le (m : ℕ) : quota m ≤ m :=
  Nat.ceil_le.mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) m])

theorem quota_upper (m : ℕ) : (quota m:ℝ) ≤ 3*m/4+1 :=
  (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3*(m:ℝ)/4)).le

def layer (a : ℝ) := ((1-a)^2-1/16)/2

theorem ramp_total (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    layer a*(m:ℝ)^2-m ≤
      ∑ j ∈ range m, max (((min j (quota m):ℕ):ℝ)-a*m) 0 := by
  have hm := Nat.cast_nonneg (α:=ℝ) m
  have hq : (quota m:ℝ) ≤ m := Nat.cast_le.mpr (quota_le m)
  have hq' : 3*(m:ℝ)/4 ≤ quota m := Nat.le_ceil _
  have h1 := (ramps m (mul_nonneg ha hm)).2
  have h2 := (ramps m (Nat.cast_nonneg (α:=ℝ) (quota m))).1
  rw [max_eq_left (sub_nonneg.mpr (mul_le_of_le_one_left hm ha'))] at h1
  rw [max_eq_left (sub_nonneg.mpr hq)] at h2
  have h3 := pow_le_pow_left₀ (sub_nonneg.mpr hq)
    (by linarith only [hq'] : (m:ℝ)-quota m ≤ m/4) 2
  have h4 : ∀ j : ℕ, max ((j:ℝ)-a*m) 0-max ((j:ℝ)-quota m) 0 ≤
      max (((min j (quota m):ℕ):ℝ)-a*m) 0 := by
    intro j
    rw [Nat.cast_min]
    apply sub_le_iff_le_add.mpr
    apply max_le _ (add_nonneg (le_max_right _ _) (le_max_right _ _))
    rcases le_total (j:ℝ) (quota m) with h|h
    · rw [min_eq_left h]
      exact le_add_of_le_of_nonneg (le_max_left _ _) (le_max_right _ _)
    rw [min_eq_right h]
    linarith only [le_max_left ((quota m:ℝ)-a*m) 0,le_max_left ((j:ℝ)-quota m) 0]
  have hs := sum_le_sum (s:=range m) (fun j _ => h4 j)
  rw [sum_sub_distrib] at hs
  unfold layer
  linarith only [hm,h1,h2,h3,hs]

end Threshold

end ReflectedPins
