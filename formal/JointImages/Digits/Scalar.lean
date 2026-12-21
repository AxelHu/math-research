import JointImages.Digits.Amplify
import JointImages.Digits.Schedule

/-!
# Separated sets with simultaneous small exact linear sumsets

The scalar digit lemma of §5. We retain the slightly stronger upper bound
of 2^n distinct real numbers for every form. Coefficients, arities and
family size are arbitrary, including zero coefficients and empty families.
-/

open Filter
noncomputable section
namespace JointImages.Digits

variable {F : Type*} [Fintype F] [DecidableEq F]
  {I : F → Type*} [∀ f, Fintype (I f)] [∀ f, DecidableEq (I f)]

/-- A single well-separated table works for all the given exact linear
images and for each sufficiently large n. -/
theorem scalar_digits (c : ∀ f, I f → ℝ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℝ,
      (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) ∧ Separated ((2 : ℝ) ^ n)⁻¹ A ∧
      (2 : ℝ) ^ ((1 - ε) * n) ≤ A.card ∧ ∀ f, (outputs (c f) A).card ≤ 2 ^ n := by
  obtain ⟨P, hP, ho⟩ := small_seed c (show (1 : ℝ) < 1 + ε / 2 by linarith)
  obtain ⟨κ, hκ, h⟩ := amplify hP
  have hP' : (2 : ℝ) ≤ P.card := by exact_mod_cast hP
  filter_upwards [copy_schedule hP' (by linarith : 0 < ε / 2) (by linarith) hκ]
    with n hn
  obtain ⟨l, hk, hlo, hhi⟩ := hn
  obtain ⟨A, hA, hs, ha, hmaps⟩ := h l _ (by positivity) hk
  refine ⟨A, hA, hs, ?_, fun f => ?_⟩
  · rw [show 2 * (ε / 2) = ε by ring] at hlo
    have hb : (P.card : ℝ) ^ l ≤ 2 * A.card := by exact_mod_cast ha
    linarith only [hlo, hb]
  · refine (hmaps (c f)).trans ?_
    have hb := (pow_le_pow_left₀ (by positivity) (ho f) l).trans hhi
    exact_mod_cast hb

end JointImages.Digits
