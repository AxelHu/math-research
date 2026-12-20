import BooleanMixing.Green

/-! The elementary densities have a positive curvature representation.
Here k is the even exponent minus two. On the left half interval the
identities are valid for every natural k. -/

noncomputable section
namespace BooleanMixing

open Set MeasureTheory

def arch (k : ℕ) (x : ℝ) : ℝ :=
  ((k : ℝ)+3) / ((k : ℝ)+2) * (1 - (1-2*x)^(k+2))

def slope (k : ℕ) (x : ℝ) : ℝ :=
  2 * ((k : ℝ)+3) * (1-2*x)^(k+1)

def bend (k : ℕ) (x : ℝ) : ℝ :=
  4 * ((k : ℝ)+3) * ((k : ℝ)+1) * (1-2*x)^k

theorem stem_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1-2*t)^(k+1)) (-2*((k : ℝ)+1)*(1-2*x)^k) x := by
  have h : HasDerivAt (fun t : ℝ => 1-2*t) (-2) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul 2).const_sub 1)
  have hh := h.pow (k+1)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hh
  convert hh using 1
  ring

theorem arch_deriv (k : ℕ) (x : ℝ) : HasDerivAt (arch k) (slope k x) x := by
  have h := ((stem_deriv (k+1) x).const_sub 1).const_mul (((k : ℝ)+3) / ((k : ℝ)+2))
  convert h using 1
  rw [slope, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem slope_deriv (k : ℕ) (x : ℝ) : HasDerivAt (slope k) (-bend k x) x := by
  have h := (stem_deriv k x).const_mul (2 * ((k : ℝ)+3))
  convert h using 1
  rw [bend]
  ring

theorem bend_continuous (k : ℕ) : Continuous (bend k) := by
  unfold bend
  fun_prop

theorem bend_pos (k : ℕ) (x : ℝ) (hx : x < 1/2) : 0 < bend k x := by
  have : 0 < 1-2*x := by linarith
  unfold bend
  positivity

theorem bend_nonneg (k : ℕ) (x : ℝ) (hx : x ≤ 1/2) : 0 ≤ bend k x := by
  have : 0 ≤ 1-2*x := by linarith
  unfold bend
  positivity

def massPrimitive (k : ℕ) (x : ℝ) : ℝ :=
  (((k : ℝ)+1) * (1-2*x)^(k+3) - ((k : ℝ)+3) * (1-2*x)^(k+1)) / 2

theorem massPrimitive_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (massPrimitive k) (bend k x * (x*(1-x))) x := by
  have h := (((stem_deriv (k+2) x).const_mul ((k : ℝ)+1)).sub
    ((stem_deriv k x).const_mul ((k : ℝ)+3))).div_const 2
  convert h using 1
  rw [bend, pow_add]
  push_cast
  ring

theorem bend_mass (k : ℕ) :
    ∫ y in (0 : ℝ)..1/2, bend k y * (y*(1-y)) = 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := massPrimitive k) (fun x _ => massPrimitive_deriv k x)]
  · norm_num [massPrimitive]
  · exact ((bend_continuous k).mul (by fun_prop)).intervalIntegrable _ _

theorem slope_half (k : ℕ) : slope k (1/2) = 0 := by
  norm_num [slope]

theorem arch_zero (k : ℕ) : arch k 0 = 0 := by
  simp [arch]

theorem arch_reflect (m : ℕ) (x : ℝ) : arch (2*m) (1-x) = arch (2*m) x := by
  unfold arch
  rw [show (1 : ℝ)-2*(1-x) = -(1-2*x) by ring]
  rw [Even.neg_pow (show Even (2*m+2) from ⟨m+1, by omega⟩)]

theorem bend_tent_left (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1/2)) :
    ∫ y in (0 : ℝ)..1/2, bend k y * min x y = arch k x := by
  have hc : Continuous (fun y => bend k y * min x y) :=
    (bend_continuous k).mul (continuous_const.min continuous_id')
  have h1 : (∫ y in (0 : ℝ)..x, bend k y * min x y) = arch k x - x*slope k x := by
    rw [intervalIntegral.integral_congr (g := fun y => bend k y * y) (by
      rw [uIcc_of_le hx.1]
      intro y hy
      simp only [min_eq_right hy.2])]
    have h (y : ℝ) : HasDerivAt (fun t => arch k t - t*slope k t) (bend k y*y) y := by
      convert (arch_deriv k y).sub ((hasDerivAt_id' y).mul (slope_deriv k y)) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h y)
      (((bend_continuous k).mul continuous_id').intervalIntegrable _ _)]
    simp [arch_zero]
  have h2 : (∫ y in x..1/2, bend k y * min x y) = x*slope k x := by
    rw [intervalIntegral.integral_congr (g := fun y => bend k y * x) (by
      rw [uIcc_of_le hx.2]
      intro y hy
      simp only [min_eq_left hy.1])]
    have h (y : ℝ) : HasDerivAt (fun t => -x*slope k t) (bend k y*x) y := by
      convert (slope_deriv k y).const_mul (-x) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => h y)
      (((bend_continuous k).mul continuous_const).intervalIntegrable _ _)]
    rw [slope_half]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x (1/2)), h1, h2]
  ring

theorem bend_tent (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..1/2, bend (2*m) y * tent x y = arch (2*m) x := by
  have hg : min x (1-x) ∈ Icc (0 : ℝ) (1/2) := by
    obtain ⟨h0,h1⟩ := hx
    refine ⟨le_min h0 (by linarith), min_le_iff.mpr ?_⟩
    by_cases h : x ≤ 1/2
    · exact Or.inl h
    · exact Or.inr (by linarith)
  unfold tent
  rw [bend_tent_left _ hg]
  rcases le_total x (1-x) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, arch_reflect]

end BooleanMixing
