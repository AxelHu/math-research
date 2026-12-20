import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
The uniform negative mixed difference of the ℓᵖ support. Apply the
ordinary mean value theorem in each variable. S is the sum of p-th
powers of all remaining coordinates.
-/

noncomputable section
namespace FiniteHeightDeficit

variable {p s x y a b c d : ℝ}

def normAt (p s x y : ℝ) := (x^p + y^p + s)^p⁻¹

def firstPartial (p s x y : ℝ) := x^(p-1) * (x^p + y^p + s)^(p⁻¹-1)

def mixedSize (p s x y : ℝ) :=
  (p-1) * x^(p-1) * y^(p-1) * (x^p + y^p + s)^(p⁻¹-2)

def uniformSize (p s : ℝ) := (p-1) * ((2:ℝ)^p + 2^p + s)^(p⁻¹-2)

theorem first_deriv (hp : 1 < p) (hs : 0 ≤ s) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (fun t => normAt p s t y) (firstPartial p s x y) x := by
  have hp0 := zero_lt_one.trans hp
  have hd := ((Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')).add_const
    (y^p)).add_const s
  have hv : 0 < x^p + y^p + s := by positivity
  convert hd.rpow_const (p := p⁻¹) (Or.inl hv.ne') using 1
  dsimp only [firstPartial]
  field_simp

theorem mixed_deriv (hp : 1 < p) (hs : 0 ≤ s) (hx : 0 < x) (hy : 0 < y) :
    HasDerivAt (firstPartial p s x) (-(mixedSize p s x y)) y := by
  have hp0 := zero_lt_one.trans hp
  have hd := ((Real.hasDerivAt_rpow_const (x := y) (p := p) (Or.inl hy.ne')).const_add
    (x^p)).add_const s
  have hv : 0 < x^p + y^p + s := by positivity
  convert (hd.rpow_const (p := p⁻¹-1) (Or.inl hv.ne')).const_mul (x^(p-1)) using 1
  dsimp only [mixedSize]
  rw [show p⁻¹-1-1 = p⁻¹-2 by ring]
  field_simp
  ring

theorem mixed_lower (hp : 1 < p) (hs : 0 ≤ s) (hx : x ∈ Set.Icc (1:ℝ) 2)
    (hy : y ∈ Set.Icc (1:ℝ) 2) :
    uniformSize p s ≤ mixedSize p s x y := by
  have hp0 := zero_lt_one.trans hp
  have hx0 := zero_lt_one.trans_le hx.1
  have hy0 := zero_lt_one.trans_le hy.1
  have he : p⁻¹-2 < 0 := by linarith [inv_le_one_of_one_le₀ hp.le]
  have hb : x^p + y^p + s ≤ (2:ℝ)^p + 2^p + s :=
    add_le_add_left (add_le_add (Real.rpow_le_rpow hx0.le hx.2 hp0.le)
      (Real.rpow_le_rpow hy0.le hy.2 hp0.le)) s
  have hr := Real.rpow_le_rpow_of_nonpos (by positivity) hb he.le
  unfold uniformSize mixedSize
  refine mul_le_mul ?_ hr (by positivity) (by have h := sub_pos.mpr hp; positivity)
  have ho := sub_pos.mpr hp
  have h₁ := Real.one_le_rpow hx.1 ho.le
  have h₂ := Real.one_le_rpow hy.1 ho.le
  exact (le_mul_of_one_le_right ho.le h₁).trans
    (le_mul_of_one_le_right (by positivity) h₂)

theorem norm_rectangle (hp : 1 < p) (hs : 0 ≤ s)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ 2)
    (hc : 1 ≤ c) (hcd : c < d) (hd : d ≤ 2) :
    uniformSize p s * (b-a) * (d-c) ≤
      normAt p s a d + normAt p s b c - normAt p s a c - normAt p s b d := by
  have ha0 := zero_lt_one.trans_le ha
  have hc0 := zero_lt_one.trans_le hc
  have hd0 := hc0.trans hcd
  have hf (t : ℝ) (ht : 0 < t) :=
    (first_deriv hp hs ht hc0).sub (first_deriv hp hs ht hd0)
  obtain ⟨x,hx,h₁⟩ := exists_hasDerivAt_eq_slope
    (fun t => normAt p s t c - normAt p s t d)
    (fun t => firstPartial p s t c - firstPartial p s t d) hab
    (fun t ht => (hf t (ha0.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hf t (ha0.trans ht.1))
  have hx0 := ha0.trans hx.1
  obtain ⟨y,hy,h₂⟩ := exists_hasDerivAt_eq_slope
    (firstPartial p s x) (fun t => -(mixedSize p s x t)) hcd
    (fun t ht => (mixed_deriv hp hs hx0 (hc0.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => mixed_deriv hp hs hx0 (hc0.trans ht.1))
  have h := mixed_lower hp hs (x := x) (y := y)
    ⟨ha.trans hx.1.le,hx.2.le.trans hb⟩ ⟨hc.trans hy.1.le,hy.2.le.trans hd⟩
  rw [eq_div_iff (sub_pos.mpr hab).ne'] at h₁
  rw [eq_div_iff (sub_pos.mpr hcd).ne'] at h₂
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (sub_pos.mpr hcd).le) (sub_pos.mpr hab).le
  linarith only [hh,h₁,congrArg (fun t => t*(b-a)) h₂]

end FiniteHeightDeficit
