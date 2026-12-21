import RestrictionMoments.Signs
import RestrictionMoments.SignedMoment
import RestrictionMoments.Sharp

/-!
# Sharp restriction from quantitative dictionaries of ratios

The dictionary hypothesis is the arithmetic input stated in Section 2.
We deliberately allow the full table of ratios on ordered pairs, using
the exponents eight and nine for the two harmless error estimates.
-/

namespace RestrictionMoments

noncomputable section
open Finset MeasureTheory SemigroupLimits Real Filter
open scoped Classical

def Dictionaries (S : Set ℤ) (D : ℕ) :=
  ∀ᶠ n in atTop, ∃ R : Finset ℚ, Ratios (2*n) (signedSet S) R ∧
    (R.card : ℝ) ≤ exp (D * (n : ℝ)^6)

variable {S : Set ℤ} {D n : ℕ} {R : Finset ℚ}

theorem table_cost (hn : 0 < n)
    (hc : (R.card : ℝ) ≤ exp (D * (n : ℝ)^6)) :
    (2 * (R.card : ℝ))^((2*n)^2) ≤ exp (((4*(D+1) : ℕ) : ℝ) * (n : ℝ)^8) := by
  have h₂ : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have hu : 2 * (R.card : ℝ) ≤ exp (1 + D * (n : ℝ)^6) := by
    rw [exp_add]
    exact mul_le_mul h₂ hc (by positivity) (exp_pos _).le
  apply (pow_le_pow_left₀ (by positivity) hu _).trans
  rw [← exp_nat_mul, exp_le_exp]
  push_cast
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he := pow_le_pow_right₀ hp (show (2 : ℕ) ≤ 8 by decide)
  linarith

theorem dictionaries_haar (hS : ∀ k ∈ S, 0 < k) (h : Dictionaries S D) :
    ∀ᶠ n in atTop, HaarEstimate S (4*(D+1)) n := by
  filter_upwards [h, eventually_gt_atTop 0] with n hh hn
  obtain ⟨R, hR, hc⟩ := hh
  intro s hs w hw δ hδ _ hv
  have hp : ∀ k ∈ s, 0 < k := fun _ hk => hS _ (hs hk)
  have he : Nonempty ↥s := by
    by_contra hem
    letI := not_nonempty_iff.mp hem
    simp at hw
  obtain ⟨a⟩ := he
  let d : Bool × ↥s := (true,a)
  have hm (i : Bool × ↥s) : ‖signValue w i‖ ≤ δ := by
    rw [sign_norm]
    linarith [hv i.2]
  have hf (i : Bool × ↥s) : ‖signValue w (flipKey s i)‖ = ‖signValue w i‖ := by
    rw [sign_norm, sign_norm]; rfl
  have h₀ : 0 ∈ signedSet S := Or.inl rfl
  have hu := signed_moment d (flipKey s) hR h₀ (signed_mem hs)
    (signKey_nonzero hp) (signKey_injective hp) negate_sign hf (sign_square hw) hδ hm
  apply le_trans _ (hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (table_cost hn hc) hδ)))
  unfold avg
  simp only [ContinuousMap.pow_apply, sign_real, ← Complex.ofReal_pow, integral_complex_ofReal,
    Complex.norm_real, Real.norm_eq_abs]
  exact le_abs_self _

theorem quantitative_restriction {I : Type*} (μ : I → Measure Point)
    [∀ i, IsProbabilityMeasure (μ i)] {K ρ ε : ℝ} (hr : 0 < ρ) (hK : 1 ≤ K)
    (hμ : ∀ i, Lorentz (μ i) ρ K) (hS : ∀ k ∈ S, 0 < k)
    (hD : Dictionaries S D) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (i : I) (s : Finset ℤ), (s : Set ℤ) ⊆ S → s.card ≤ N →
      (∑ k ∈ s, ‖∫ x, (fourier k : Wave) x ∂μ i‖ ^ 2) ≤
        (ρ+ε) * log (log N) :=
  sharp_restriction μ hr hK hμ (dictionaries_haar hS hD) hε

end
end RestrictionMoments
