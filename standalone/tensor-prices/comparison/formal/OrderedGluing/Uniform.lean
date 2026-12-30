module

public import OrderedGluing.Linear

@[expose] public section

/-!
# A single uniform input

Constant tests give a lower estimate to first order in the squared
distance to the trivial phase. This will force optimality of the
coefficient in the uniform exponential inequality.
-/

noncomputable section
namespace OrderedPhases.Power.Six

def flatLaw : Law X where
  mass _ := 1/27
  nonneg _ := by norm_num
  total := by
    rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]
    norm_num

theorem chord_cube (z : Circle) :
    chord (z^3)^2 = chord z ^ 2 * (3 - chord z ^ 2)^2 := by
  have he := Circle.normSq_coe z
  rw [chord_eq, chord_eq, Circle.coe_pow]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
    Complex.normSq_apply] at he ⊢
  linear_combination 6 * (z : ℂ).re * he

theorem flat_mean (z : Circle) :
    mean flatLaw (phase z) = (1 + (z : ℂ) + (z : ℂ)^2) / 3 := by
  have h (a : F) :
      ∑ b : F × F, (↑(flatLaw.mass (a,b)) : ℂ) * (phase z (a,b) : ℂ) =
        (↑(uniform.mass a) : ℂ) * symbol z a := by
    simp only [flatLaw, phase, uniform, symbol, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, card_F, nsmul_eq_mul]
    push_cast
    ring
  rw [mean, Fintype.sum_prod_type]
  simp_rw [h]
  change average uniform (symbol z) = _
  rw [uniform_sum]
  simp only [symbol, ZMod.val_zero, show (1:F).val = 1 by rfl,
    show (2:F).val = 2 by rfl, pow_zero, pow_one, Circle.coe_one, Circle.coe_pow]

theorem flat_lower (z : Circle) :
    1 - chord z ^ 2 / 3 ≤ value readout flatLaw (phase z) := by
  let f := fun _ : J => fun _ : F => neutral
  have he : payoff readout flatLaw (phase z) f = mean flatLaw (phase z) := by
    simp [payoff, f, neutral, mean]
  have hv := test_le readout flatLaw (phase z) f
  rw [he, flat_mean] at hv
  have hz : (z : ℂ) ≠ 0 := by
    intro h
    have hn := Circle.norm_coe z
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  have hmul : (1 + (z : ℂ) + (z : ℂ)^2) / 3 =
      (z : ℂ) * (((z : ℂ)⁻¹ + 1 + (z : ℂ))/3) := by
    rw [← mul_div_assoc, mul_add, mul_add, mul_inv_cancel₀ hz, mul_one, pow_two]
  rw [hmul, norm_mul, Circle.norm_coe, one_mul] at hv
  apply le_trans _ ((Complex.re_le_norm _).trans hv)
  rw [chord_eq]
  simp [Complex.inv_re, Circle.normSq_coe, div_eq_mul_inv]
  linarith

end OrderedPhases.Power.Six
