import LocalPollard.PeriodicScoreSupport

/-! A one-sided quadratic error certificate for the three-coordinate variation.
The two input lengths increase and the test length decreases. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

def remainder (p q a x y b : ℝ) : ℝ :=
  arcCost x y b - arcCost p q a -
    ((x-p)*marginal p q a + (y-q)*marginal q p a + (b-a)*marginal a p q)

variable {p q a x y b r : ℝ}

theorem remainder_bounds (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) (h₁ : p ≤ x) (h₂ : q ≤ y)
    (h₃ : b ≤ a) (h₄ : x-p+(y-q) ≤ r/2) (h₅ : a-b ≤ r) :
    remainder p q a x y b ∈ Icc (-(r^2)/2) (3*r^2/4) := by
  have hd : 0 ≤ r/2 := by linarith only [hr]
  constructor
  · have f₁ := arcCost_support hp.1 hx.1 hq ha
    have f₂ := arcCost_support hq.1 hy.1 hx ha
    have f₃ := arcCost_support ha.1 hb.1 hx hy
    rw [arcCost_swap q x a, arcCost_swap y x a] at f₂
    rw [← arcCost_turn x y a, ← arcCost_turn x y b] at f₃
    have m₂ : marginal q p a ≤ marginal q x a + 0 := by
      apply marginal_shift (le_refl 0) <;> linarith only [h₁]
    have m₃ : marginal a x y ≤ marginal a p q + r/2 := by
      apply marginal_shift hd <;> linarith only [h₁,h₂,h₄,hr]
    have g₂ := mul_le_mul_of_nonneg_left m₂ (sub_nonneg.mpr h₂)
    have g₃ := mul_le_mul_of_nonneg_left m₃ (sub_nonneg.mpr h₃)
    unfold remainder
    linarith only [f₁,f₂,f₃,g₂,g₃,mul_le_mul_of_nonneg_right h₅ hd]
  · have f₁ := arcCost_support hx.1 hp.1 hq ha
    have f₂ := arcCost_support hy.1 hq.1 hx ha
    have f₃ := arcCost_support hb.1 ha.1 hx hy
    rw [arcCost_swap q x a, arcCost_swap y x a] at f₂
    rw [← arcCost_turn x y a, ← arcCost_turn x y b] at f₃
    have m₁ : marginal x q a ≤ marginal p q a + r/2 := by
      apply marginal_shift hd <;> linarith only [h₂,h₄,hr]
    have m₂ : marginal y x a ≤ marginal q p a + r/2 := by
      apply marginal_shift hd <;> linarith only [h₁,h₂,h₄,hr]
    have m₃ : marginal a p q ≤ marginal b x y + r/2 := by
      apply marginal_shift hd <;> linarith only [h₁,h₂,h₅,hr]
    have g₁ := mul_le_mul_of_nonneg_left m₁ (sub_nonneg.mpr h₁)
    have g₂ := mul_le_mul_of_nonneg_left m₂ (sub_nonneg.mpr h₂)
    have g₃ := mul_le_mul_of_nonneg_left m₃ (sub_nonneg.mpr h₃)
    unfold remainder
    linarith only [f₁,f₂,f₃,g₁,g₂,g₃,mul_le_mul_of_nonneg_right h₄ hd,
      mul_le_mul_of_nonneg_right h₅ hd]

/-- In the two-layer model the extra mass has a triangular dependence on
the main arc length. -/
def foldedMass (θ r p : ℝ) := p + r*tent θ p

variable {θ : ℝ}

theorem tent_bounds (hθ : θ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) :
    tent θ p ∈ Icc (0 : ℝ) (1/4) ∧ tent θ p ≤ 1-p := by
  unfold tent
  have h0 := mul_le_of_le_one_left hp.1 hθ.2
  have h1 := mul_le_of_le_one_right hθ.1 hp.2
  have hm : θ*p ≤ min p θ := le_min h0 h1
  have hu : min p θ - θ*p ≤ θ*(1-θ) := by
    rcases le_total p θ with h|h
    · rw [min_eq_left h]
      linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hθ.2)]
    · rw [min_eq_right h]
      linarith only [mul_le_mul_of_nonneg_left h hθ.1]
  have hf := mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr hp.2)
  exact ⟨⟨sub_nonneg.mpr hm,by linarith only [hu,sq_nonneg (θ-1/2)]⟩,
    by linarith only [min_le_right p θ,hf]⟩

theorem foldedMass_bounds (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hp : p ∈ Icc (0 : ℝ) 1) :
    foldedMass θ r p ∈ Icc (0 : ℝ) 1 ∧ p ≤ foldedMass θ r p ∧
      foldedMass θ r p - p ≤ r/4 := by
  obtain ⟨⟨hn,hu⟩,ht⟩ := tent_bounds hθ hp
  have h0 := mul_nonneg hr.1 hn
  have h1 := mul_le_of_le_one_left hn hr.2
  unfold foldedMass
  exact ⟨⟨add_nonneg hp.1 h0, by linarith only [h1,ht]⟩,
    le_add_of_nonneg_right h0, by linarith only [mul_le_mul_of_nonneg_left hu hr.1]⟩

end LocalPollard.PeriodicScore
