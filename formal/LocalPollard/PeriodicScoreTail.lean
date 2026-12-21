import LocalPollard.PeriodicScoreFinite

/-! The first variation near full coverage and a sharper error bound
when the test length is unchanged. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

variable {θ r s t p q a : ℝ}

private theorem primitive_left_bound (hθ : θ ∈ Icc (0 : ℝ) 1) (hst : s ≤ t)
    (ht : t ≤ θ) : primitive θ t - primitive θ s ≤ (t-s)/4 := by
  rw [primitive_left ht,primitive_left (hst.trans ht)]
  have he : (1-θ)*(t+s) ≤ 1/2 := by
    have hc := mul_le_mul_of_nonneg_left (by linarith only [hst,ht] : t+s ≤ 2*θ)
      (sub_nonneg.mpr hθ.2)
    linarith only [hc,sq_nonneg (θ-1/2)]
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hst)]

private theorem primitive_right_bound (hθ : θ ∈ Icc (0 : ℝ) 1) (hst : s ≤ t)
    (hs : θ ≤ s) : primitive θ t - primitive θ s ≤ (t-s)/4 := by
  rw [primitive_right hs,primitive_right (hs.trans hst)]
  have he : θ*(2-t-s) ≤ 1/2 := by
    have hc := mul_le_mul_of_nonneg_left (by linarith only [hst,hs] : 2-t-s ≤ 2*(1-θ)) hθ.1
    linarith only [hc,sq_nonneg (θ-1/2)]
  linarith only [mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hst)]

theorem primitive_bound (hθ : θ ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    primitive θ t - primitive θ s ≤ (t-s)/4 := by
  rcases le_total t θ with ht|ht
  · exact primitive_left_bound hθ hst ht
  rcases le_total θ s with hs|hs
  · exact primitive_right_bound hθ hst hs
  linarith only [primitive_left_bound hθ hs le_rfl,primitive_right_bound hθ ht le_rfl]

private theorem gain_tail (hθ : θ ∈ Icc (0 : ℝ) 1) (hp : 0 ≤ p)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    gain θ p q a ≤ (1-a)/4 := by
  have hd : |q+a-1| ≤ 1-|q-a| := by
    rcases le_total q a with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      exact abs_le.mpr ⟨by linarith only [hq.1],by linarith only [ha.2]⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact abs_le.mpr ⟨by linarith only [ha.1],by linarith only [hq.2]⟩
  have hu : min p (1-|q-a|) - min p |q+a-1| ≤ 2*(1-a) := by
    rcases le_total p |q+a-1| with h|h
    · rw [min_eq_left h]
      linarith only [min_le_left p (1-|q-a|),ha.2]
    · rw [min_eq_right h]
      linarith only [min_le_right p (1-|q-a|),neg_le_abs (q-a),le_abs_self (q+a-1)]
  have hc := primitive_bound hθ (min_le_min (le_refl p) hd)
  linarith only [hu,hc,gain_primitive hθ.1 hp hq ha]

theorem leading_tail (hθ : θ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    leading θ p q a ≤ (1-a)/2 := by
  unfold leading
  linarith only [gain_tail hθ hp.1 hq ha,gain_tail hθ hq.1 hp ha]

private theorem unchanged_upper {x y : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r)
    (h₁ : p ≤ x) (h₂ : q ≤ y) (h₃ : x-p+(y-q) ≤ r/2) :
    remainder p q a x y a ≤ r^2/4 := by
  have hd : 0 ≤ r/2 := by linarith only [hr]
  have f₁ := arcCost_support hx.1 hp.1 hq ha
  have f₂ := arcCost_support hy.1 hq.1 hx ha
  rw [arcCost_swap q x a,arcCost_swap y x a] at f₂
  have m₁ : marginal x q a ≤ marginal p q a + r/2 := by
    apply marginal_shift hd <;> linarith only [h₂,h₃,hr]
  have m₂ : marginal y x a ≤ marginal q p a + r/2 := by
    apply marginal_shift hd <;> linarith only [h₁,h₂,h₃,hr]
  have g₁ := mul_le_mul_of_nonneg_left m₁ (sub_nonneg.mpr h₁)
  have g₂ := mul_le_mul_of_nonneg_left m₂ (sub_nonneg.mpr h₂)
  unfold remainder
  linarith only [f₁,f₂,g₁,g₂,mul_le_mul_of_nonneg_right h₃ hd]

theorem exact_upper (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    layerGap θ r p q a a ≤ r*leading θ p q a + 5*r^2/4 := by
  obtain ⟨hx,h₁,h₃⟩ := foldedMass_bounds hθ hr hp
  obtain ⟨hy,h₂,h₄⟩ := foldedMass_bounds hθ hr hq
  have he := unchanged_upper hp hq ha hx hy hr.1 h₁ h₂ (by linarith only [h₃,h₄])
  have hc := mul_le_mul_of_nonneg_left (correction_bounds hθ hp hq ha).1 (sq_nonneg r)
  linarith only [he,hc,layerGap_identity θ r p q a a]

end LocalPollard.PeriodicScore
