import HolomorphicSpectra.Values

/-!
# Limiting profiles

Here z is the cost λc. The two functions below are the limits in the
last section of the paper. No dimension or limit assertion is assumed
in the algebraic calculation of their maxima.
-/

noncomputable section
namespace HolomorphicSpectra.Profile

def trueValue (d r z : ℝ) : ℝ := max r (d-z)

def trial (d r z : ℝ) : ℝ := d - (d-r) * min 1 (z/d)

def excess (d r z : ℝ) : ℝ := trial d r z - trueValue d r z

def score (d r z y : ℝ) : ℝ := min d (d*y+r) - z*y

variable {d r z y : ℝ}

theorem spatial_bound (hy : y ∈ Set.Icc (0 : ℝ) 1) (d r z : ℝ) :
    r + (d-r-z)*y ≤ trueValue d r z := by
  have h0 : r ≤ trueValue d r z := le_max_left _ _
  have h1 : d-z ≤ trueValue d r z := le_max_right _ _
  linarith only [mul_le_mul_of_nonneg_right h0 (sub_nonneg.mpr hy.2),
    mul_le_mul_of_nonneg_right h1 hy.1]

theorem trial_bound (hd : 0 < d) (hz : 0 ≤ z) (hy : 0 ≤ y) (r : ℝ) :
    score d r z y ≤ trial d r z := by
  unfold score trial
  rcases le_total z d with h | h
  · rw [min_eq_right ((div_le_one hd).mpr h)]
    let b := min d (d*y+r)
    have h1 : b ≤ d := min_le_left _ _
    have h2 : b ≤ d*y+r := min_le_right _ _
    have he : z/d * d = z := div_mul_cancel₀ _ hd.ne'
    have hp : 0 ≤ 1-z/d := sub_nonneg.mpr ((div_le_one hd).mpr h)
    linarith only [mul_le_mul_of_nonneg_right h1 hp, mul_le_mul_of_nonneg_right h2
        (div_nonneg hz hd.le), he, congrArg (fun x => x*y) he]
  rw [min_eq_left ((one_le_div hd).mpr h)]
  linarith only [min_le_right d (d*y+r), mul_le_mul_of_nonneg_right h hy]

theorem trial_attained (hd : 0 < d) (hr : r ∈ Set.Icc (0 : ℝ) d) (z : ℝ) :
    ∃ y ∈ Set.Icc (0 : ℝ) 1, (y = 0 ∨ y = (d-r)/d) ∧ score d r z y = trial d r z := by
  rcases le_total z d with h | h
  · refine ⟨(d-r)/d, ⟨div_nonneg (sub_nonneg.mpr hr.2) hd.le,
      (div_le_one hd).mpr (sub_le_self _ hr.1)⟩, Or.inr rfl, ?_⟩
    unfold score trial
    rw [mul_div_cancel₀ _ hd.ne', sub_add_cancel, min_self,
      min_eq_right ((div_le_one hd).mpr h)]
    ring
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, Or.inl rfl, ?_⟩
  unfold score trial
  rw [mul_zero, zero_add, min_eq_right hr.2, min_eq_left ((one_le_div hd).mpr h)]
  ring

theorem rising (hd : 0 < d) (hr : 0 ≤ r) (hz : z ≤ d-r) :
    excess d r z = z*r/d := by
  have h1 : r ≤ d-z := by linarith only [hz]
  have h2 : z ≤ d := hz.trans (sub_le_self _ hr)
  unfold excess trial trueValue
  rw [max_eq_right h1, min_eq_right ((div_le_one hd).mpr h2)]
  field_simp
  ring

theorem falling (hd : 0 < d) (hz : d-r ≤ z) (hz' : z ≤ d) :
    excess d r z = (d-r)*(d-z)/d := by
  have h1 : d-z ≤ r := by linarith only [hz]
  unfold excess trial trueValue
  rw [max_eq_left h1, min_eq_right ((div_le_one hd).mpr hz')]
  field_simp
  ring

theorem past (hd : 0 < d) (hr : 0 ≤ r) (hz : d ≤ z) :
    excess d r z = 0 := by
  have h1 : d-z ≤ r := (sub_nonpos.mpr hz).trans hr
  unfold excess trial trueValue
  rw [max_eq_left h1, min_eq_left ((one_le_div hd).mpr hz)]
  ring

theorem peak (hd : 0 < d) (hr : r ∈ Set.Icc (0 : ℝ) d) (z : ℝ) :
    excess d r z ≤ excess d r (d-r) := by
  rw [rising hd hr.1 (le_refl (d-r))]
  rcases le_total z (d-r) with h | h
  · rw [rising hd hr.1 h]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hr.1) hd.le
  rcases le_total z d with h' | h'
  · rw [falling hd h h']
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [h]) (sub_nonneg.mpr hr.2)) hd.le
  rw [past hd hr.1 h']
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) hr.1) hd.le

theorem quarter (hd : 0 < d) (hr : r ∈ Set.Icc (0 : ℝ) d) (z : ℝ) :
    excess d r z ≤ d/4 := by
  apply (peak hd hr z).trans
  rw [rising hd hr.1 (le_refl (d-r))]
  apply (div_le_iff₀ hd).mpr
  nlinarith only [sq_nonneg (d/2-r)]

theorem attained_quarter (hd : 0 < d) : excess d (d/2) (d/2) = d/4 := by
  rw [rising hd (half_pos hd).le (by linarith)]
  field_simp
  ring

end HolomorphicSpectra.Profile
