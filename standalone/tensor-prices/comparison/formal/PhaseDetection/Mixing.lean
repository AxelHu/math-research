module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rigidity of mixed quadratic tests

For an odd finite field, agreement of the quadratic characters on the
one-parameter pencil a + b t² forces proportionality. The proof compares
the two Euler powers as polynomials, then uses coprimality when the two
coefficient pairs are independent. No endpoint hypotheses are needed.

If only zeros can be detected, two squared parameters suffice over any
finite field, including characteristic two.
-/

namespace PhaseDetection.Mixing

open Polynomial

variable {F : Type*} [Field F] [Fintype F]

private theorem pencil_bound (hF : ringChar F ≠ 2) (a b : F) :
    ((C a + C b * X^2) ^ (Fintype.card F / 2)).natDegree < Fintype.card F := by
  rw [natDegree_pow, natDegree_C_add]
  calc
    _ ≤ (Fintype.card F / 2) * (X^2 : F[X]).natDegree :=
      Nat.mul_le_mul_left _ (natDegree_C_mul_le _ _)
    _ = Fintype.card F - 1 := by
      rw [natDegree_X_pow, Nat.mul_comm,
        Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hF)]
    _ < Fintype.card F := Nat.sub_lt Fintype.card_pos Nat.one_pos

omit [Fintype F] in
private theorem unit_pencil {a b : F} (h : IsUnit (C a + C b * X^2)) : b = 0 := by
  by_contra hb
  have hz := natDegree_eq_zero_of_isUnit h
  rw [natDegree_C_add, natDegree_C_mul hb, natDegree_X_pow] at hz
  exact (by decide : (2 : ℕ) ≠ 0) hz

omit [Fintype F] in
/-- Equality of nontrivial polynomial powers forces the two pairs of
coefficients to have vanishing determinant. -/
private theorem pencil_rigidity {a b c d : F} {m : ℕ} (hm : 0 < m)
    (heq : (C a + C b * X^2)^m = (C c + C d * X^2)^m) : a*d = b*c := by
  by_contra hne
  have det : a*d - b*c ≠ 0 := sub_ne_zero.mpr hne
  have cop : IsCoprime (C a + C b * X^2) (C c + C d * X^2) := by
    refine ⟨C ((a*d - b*c)⁻¹) * C d, -(C ((a*d - b*c)⁻¹) * C b), ?_⟩
    calc
      _ = C ((a*d - b*c)⁻¹) * C (a*d - b*c) := by
        simp only [map_sub, map_mul]
        ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ det, map_one]
  have hb : b = 0 := unit_pencil
    ((cop.pow_right (n := m)).isUnit_of_dvd (heq ▸ dvd_pow_self _ hm.ne'))
  have hd : d = 0 := unit_pencil
    ((cop.symm.pow_right (n := m)).isUnit_of_dvd (heq.symm ▸ dvd_pow_self _ hm.ne'))
  exact hne (by rw [hb, hd, mul_zero, zero_mul])

/-- Agreement on every two-term mixture forces proportionality,
even if one pair has a zero coordinate or is the zero pair. -/
theorem quadraticChar_rigidity [DecidableEq F] (hF : ringChar F ≠ 2)
    {a b c d : F}
    (h : ∀ t : F, quadraticChar F (a + b*t^2) = quadraticChar F (c + d*t^2)) :
    a*d = b*c := by
  have hm : 0 < Fintype.card F / 2 := Nat.div_pos Fintype.one_lt_card Nat.two_pos
  apply pencil_rigidity hm
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ Function.injective_id
  · intro t
    simp only [id_eq, eval_pow, eval_add, eval_C, eval_mul, eval_X,
      ← quadraticChar_eq_pow_of_char_ne_two' hF, h t]
  · exact max_lt (pencil_bound hF a b) (pencil_bound hF c d)

/-- Distinct projective ratios give different responses at some mixing parameter. -/
theorem quadraticChar_separates [DecidableEq F] (hF : ringChar F ≠ 2)
    {a b c d : F} (hne : a*d ≠ b*c) :
    ∃ t : F, quadraticChar F (a + b*t^2) ≠ quadraticChar F (c + d*t^2) := by
  by_contra! h
  exact hne (quadraticChar_rigidity hF h)

/-- Every element of a finite field, including characteristic two, is a
sum of two squares. In odd characteristic use the two quadratic images. -/
theorem sum_two_squares (x : F) : ∃ s t : F, s^2 + t^2 = x := by
  by_cases hF : ringChar F = 2
  · obtain ⟨s, hs⟩ := FiniteField.isSquare_of_char_two hF x
    exact ⟨s, 0, by simpa [sq] using hs.symm⟩
  let f : F[X] := X ^ 2
  let g : F[X] := X ^ 2 - C x
  obtain ⟨s, t, h⟩ : ∃ s t, f.eval s + g.eval t = 0 :=
    @FiniteField.exists_root_sum_quadratic _ _ _ _ f g (degree_X_pow 2)
      (degree_X_pow_sub_C (by decide) _) (FiniteField.odd_card_of_char_ne_two hF)
  refine ⟨s, t, sub_eq_zero.mp ?_⟩
  simpa only [f, g, eval_C, eval_X, eval_pow, eval_sub, ← add_sub_assoc] using h

/-- A witness to one-sided separation of zero sets, valid over every
finite field. -/
theorem zero_separates {a b c d : F} (hb : b ≠ 0) (hne : a*d ≠ b*c) :
    ∃ s t : F, a + b*s^2 + b*t^2 = 0 ∧ c + d*s^2 + d*t^2 ≠ 0 := by
  obtain ⟨s, t, hst⟩ := sum_two_squares (-a/b)
  refine ⟨s, t, ?_, ?_⟩
  · rw [add_assoc, ← mul_add, hst, mul_div_cancel₀ _ hb, add_neg_cancel]
  · rw [add_assoc, ← mul_add, hst]
    intro he
    apply hne
    have h : b*c + d*(-a) = 0 := by
      rw [← mul_div_cancel₀ (-a) hb, mul_left_comm d, ← mul_add, he, mul_zero]
    rw [mul_neg, ← sub_eq_add_neg, sub_eq_zero] at h
    exact (mul_comm _ _).trans h.symm

/-- Equal zero sets of the three-term tests force the same ratio. -/
theorem zero_rigidity {a b c d : F} (hb : b ≠ 0)
    (h : ∀ s t : F, a + b*s^2 + b*t^2 = 0 ↔ c + d*s^2 + d*t^2 = 0) :
    a*d = b*c := by
  by_contra hne
  obtain ⟨s, t, h₁, h₂⟩ := zero_separates hb hne
  exact h₂ ((h s t).mp h₁)

end PhaseDetection.Mixing
