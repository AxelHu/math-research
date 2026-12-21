import PhaseScales.SevenFrames

/-!
# Middle-coefficient coordinates for the quotient

Five frames suffice. Each of their first and second vectors has value
one at the same anchor. Three differences separate the three coordinates.
-/

namespace PhaseScales.Seven

open PhaseDetection PhaseDetection.MDS PhaseDetection.Glue

variable {p : ℕ} [Fact p.Prime]

noncomputable def middle (A B C : ZMod p) : QuadraticForm (ZMod p) (Cubic p) :=
  A • QuadraticMap.linMulLin (LinearMap.proj 1) (LinearMap.proj 1) +
    (2 * B) • QuadraticMap.linMulLin (LinearMap.proj 1) (LinearMap.proj 2) +
    C • QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 2)

theorem middle_apply (A B C : ZMod p) (x : Cubic p) :
    middle A B C x = A * x 1 ^ 2 + 2 * B * (x 1 * x 2) + C * x 2 ^ 2 := by
  rw [pow_two,pow_two]
  rfl

theorem twist_middle (z : ZMod p) : twist z = middle 1 0 z := by
  ext x
  rw [twist_apply, middle_apply]
  ring

noncomputable def factor (p : ℕ) [Fact p.Prime] : ZMod p :=
  -180 * ((9 : ZMod p)⁻¹)^2

theorem factor_ne (hp : 5 < p) : factor p ≠ 0 := by
  have h₂ : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (odd_char hp)
  have h₅ : (5 : ZMod p) ≠ 0 := by
    simpa using small_ne hp (a := 5) (by decide) (by decide)
  rw [factor, show (-180 : ZMod p) = -(2 * 2 * 5 * 9) by ring]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h₂ h₂) h₅)
    (nine_ne hp))) (pow_ne_zero _ (inv_ne_zero (nine_ne hp)))

theorem middle_polar (A B C : ZMod p) (x y : Cubic p) :
    (middle A B C).polarBilin x y =
      2 * (A * (x 1 * y 1) + B * (x 1 * y 2 + x 2 * y 1) + C * (x 2 * y 2)) := by
  simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, middle_apply, Pi.add_apply]
  ring

theorem first_response (hp : 5 < p) (A B C : ZMod p) :
    (sample hp 0).delta (sample hp 1) (middle A B C) = factor p * (A + C) := by
  rw [Frame.delta, middle_polar, middle_polar]
  simp [sample, unitVector, left, right, div_eq_mul_inv]
  unfold factor
  ring

theorem second_response (hp : 5 < p) (A B C : ZMod p) :
    2 * (sample hp 2).delta (sample hp 3) (middle A B C) =
      factor p * (2 * (A - C) - B) := by
  rw [Frame.delta, middle_polar, middle_polar]
  simp [sample, unitVector, left, right, div_eq_mul_inv]
  unfold factor
  ring

theorem cross_response (hp : 5 < p) (A B C : ZMod p) :
    2 * (sample hp 3).delta (sample hp 4) (middle A B C) = factor p * (-3 * B) := by
  rw [Frame.delta, middle_polar, middle_polar]
  simp [sample, unitVector, left, right, div_eq_mul_inv]
  unfold factor
  ring

theorem first_twist (hp : 5 < p) (z : ZMod p) :
    (sample hp 0).delta (sample hp 1) (twist z) = factor p * (1 + z) := by
  rw [twist_middle, first_response]

theorem second_twist (hp : 5 < p) (z : ZMod p) :
    (sample hp 2).delta (sample hp 3) (twist z) = factor p * (1 - z) := by
  apply mul_left_cancel₀ (Ring.two_ne_zero (odd_char hp))
  rw [twist_middle, second_response]
  ring

/-- In particular the three middle monomials are independent modulo
the readout squares. By the dimension calculation these form a basis. -/
theorem middle_local_iff (hp : 5 < p) (A B C : ZMod p) :
    middle A B C ∈ squareSpace (readout p) ↔ A = 0 ∧ B = 0 ∧ C = 0 := by
  constructor
  · intro hl
    have hi := invisible_of_mem_squareSpace hl
    have hz (i j : Fin 5) : (sample hp i).delta (sample hp j) (middle A B C) = 0 := by
      by_contra h
      exact Frame.not_invisible (sub_ne_zero.mp h) hi
    have h₁ := first_response hp A B C
    have h₂ := second_response hp A B C
    have h₃ := cross_response hp A B C
    rw [hz, eq_comm] at h₁
    rw [hz, mul_zero, eq_comm] at h₂ h₃
    have hs := (mul_eq_zero.mp h₁).resolve_left (factor_ne hp)
    have hd := (mul_eq_zero.mp h₂).resolve_left (factor_ne hp)
    have h₃' := (mul_eq_zero.mp h₃).resolve_left (factor_ne hp)
    have hn : (3 : ZMod p) ≠ 0 := by
      simpa using small_ne hp (a := 3) (by decide) (by decide)
    have hb := (mul_eq_zero.mp h₃').resolve_left (neg_ne_zero.mpr hn)
    rw [hb, sub_zero] at hd
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (Ring.two_ne_zero (odd_char hp)))
    rw [he, ← two_mul] at hs
    have hc := (mul_eq_zero.mp hs).resolve_left (Ring.two_ne_zero (odd_char hp))
    exact ⟨he.trans hc, hb, hc⟩
  · rintro ⟨rfl,rfl,rfl⟩
    simp [middle]

theorem twist_nonlocal (hp : 5 < p) (z : ZMod p) :
    twist z ∉ squareSpace (readout p) := by
  rw [twist_middle, middle_local_iff hp]
  simp

end PhaseScales.Seven
