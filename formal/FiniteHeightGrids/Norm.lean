import FiniteHeightGrids.Moments

/-!
A strict triangle inequality for the weighted root whenever two positive
vectors differ in direction. This also gives the nonstrict inequality
for nonzero nonnegative vectors with matching directions.
-/

noncomputable section
namespace FiniteHeightGrids

variable {I : Type*} [Fintype I] {p : ℝ} {w x y : I → ℝ}

def divide (x : I → ℝ) (s : ℝ) : I → ℝ := fun i => x i / s

theorem moment_div (p : ℝ) (w : I → ℝ) (hx : ∀ i, 0 ≤ x i)
    {s : ℝ} (hs : 0 ≤ s) :
    moment p w (divide x s) = moment p w x / s^p := by
  rw [moment,moment,div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [divide,Real.div_rpow (hx i) hs,div_eq_mul_inv,mul_assoc]

theorem unit_moment (hp : 1 < p) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, 0 ≤ x i) (hx' : ∃ i, 0 < x i) :
    moment p w (divide x (root p w x)) = 1 := by
  have ht := moment_pos hw hx hx' p
  rw [moment_div p w hx (root_pos hw hx hx' p).le,root,
    Real.rpow_inv_rpow ht.le (zero_lt_one.trans hp).ne',div_self ht.ne']

omit [Fintype I] in
theorem mix_div (x y : I → ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    mix (s/(s+t)) (t/(s+t)) (divide x s) (divide y t) =
      divide (x+y) (s+t) := by
  ext i
  simp only [mix,divide,Pi.add_apply]
  field_simp

theorem root_triangle (hp : 1 < p) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hx' : ∃ i, 0 < x i) (hy' : ∃ i, 0 < y i) :
    root p w (x+y) ≤ root p w x + root p w y ∧
    (divide x (root p w x) ≠ divide y (root p w y) →
      root p w (x+y) < root p w x + root p w y) := by
  let s := root p w x
  let t := root p w y
  have hs : 0 < s := root_pos hw hx hx' p
  have ht : 0 < t := root_pos hw hy hy' p
  have h := add_pos hs ht
  have ha := div_pos hs h
  have hb := div_pos ht h
  have hab : s/(s+t)+t/(s+t)=1 := by rw [← add_div,div_self h.ne']
  have hsx (i : I) : 0 ≤ divide x s i := div_nonneg (hx i) hs.le
  have hty (i : I) : 0 ≤ divide y t i := div_nonneg (hy i) ht.le
  have hxy (i : I) : 0 ≤ (x+y) i := add_nonneg (hx i) (hy i)
  have hxy' : ∃ i, 0 < (x+y) i := by
    obtain ⟨i,hi⟩ := hx'
    exact ⟨i,add_pos_of_pos_of_nonneg hi (hy i)⟩
  have hms : moment p w (divide x s) = 1 := unit_moment hp hw hx hx'
  have hmt : moment p w (divide y t) = 1 := unit_moment hp hw hy hy'
  have hp0 := zero_lt_one.trans hp
  have him := (moment_pos hw hxy hxy' p).le
  have hh := Real.rpow_pos_of_pos h p
  constructor
  · have hv := moment_mix hp hw hsx hty ha hb hab
    rw [mix_div x y hs ht,hms,hmt,mul_one,mul_one,hab,moment_div p w hxy h.le,
      div_le_one hh] at hv
    have hu := Real.rpow_le_rpow him hv (inv_pos.mpr hp0).le
    rw [Real.rpow_rpow_inv h.le hp0.ne'] at hu
    exact hu
  · intro hne
    have hv := moment_mix_strict hp hw hsx hty hne ha hb hab
    rw [mix_div x y hs ht,hms,hmt,mul_one,mul_one,hab,moment_div p w hxy h.le,
      div_lt_one hh] at hv
    have hu := Real.rpow_lt_rpow him hv (inv_pos.mpr hp0)
    rw [Real.rpow_rpow_inv h.le hp0.ne'] at hu
    exact hu

omit [Fintype I] in
theorem directions_ne {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {i j : I} (hi : x i = y i) (hi' : 0 < x i) (hj : x j ≠ y j) :
    divide x s ≠ divide y t := by
  intro he
  have he' : x i / s = y i / t := congrFun he i
  rw [← hi,div_eq_div_iff hs.ne' ht.ne'] at he'
  have hts := mul_left_cancel₀ hi'.ne' he'
  subst t
  exact hj ((div_left_inj' hs.ne').mp (show x j / s = y j / s from congrFun he j))

end FiniteHeightGrids
