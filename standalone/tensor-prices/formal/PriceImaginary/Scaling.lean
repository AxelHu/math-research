module
public import PriceImaginary.Alphabet
public import PriceImaginary.First
import Mathlib.Tactic.Ring

/-!
# Scaling the five-letter computation to any nonsquare

If D = 2c², send a + bX + dX² to c²a + cbX + dX² and evaluate
at ct. The column is multiplied by the same nonzero factor c², and
the marked row condition is unchanged. All coefficients in the new
alphabet are transported along the specified field isomorphism.
-/

@[expose] public section

namespace PhasePrices.Imaginary.Five

open Polynomial Affine

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

variable {K : Type*} [Field K] (e : F ≃+* K) (c : K)

include e in
theorem scale_exists {D : K} (hD : ¬ IsSquare D) :
    ∃ c : K, c ≠ 0 ∧ D = 2*c^2 := by
  have h : ∀ x : F, (∀ t : F, x ≠ t * t) → ∃ y : F, y ≠ 0 ∧ x = 2*y^2 := by
    decide +kernel
  have hn (t : F) : e.symm D ≠ t * t := by
    intro he
    apply hD
    refine ⟨e t, ?_⟩
    rw [← map_mul, ← he, e.apply_symm_apply]
  obtain ⟨y,hy,he⟩ := h (e.symm D) hn
  refine ⟨e y, (map_ne_zero_iff e e.injective).mpr hy, ?_⟩
  simpa only [e.apply_symm_apply, map_mul, map_ofNat, map_pow] using congrArg e he

noncomputable def scaled (x : Row) : Alphabet K 1 :=
  ⟨C (c^2 * e x.1) + C (c * e x.2.1) * X + C (e x.2.2) * X ^ 2, by
    apply mem_alphabet.mpr
    apply (natDegree_add_le ..).trans
    apply max_le
    · apply (natDegree_add_le ..).trans
      refine max_le (by rw [natDegree_C]; exact Nat.zero_le _) ((natDegree_C_mul_le _ _).trans ?_)
      rw [natDegree_X]
      decide
    · exact (natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow 2)⟩

theorem scaled_value (x : Row) (t : Fin 5) :
    letters readout (c * e t) (scaled e c x) = c^2 * e (read t x) := by
  let u : F := t
  change (scaled e c x).val.eval (c * e u) = c^2 * e (value x u)
  simp only [scaled, value, eval_add, eval_mul, eval_pow, eval_C, eval_X, map_add, map_mul, map_pow]
  ring

theorem scaled_inj (hc : c ≠ 0) : Function.Injective (scaled e c) := by
  intro x y h
  have h₀ := congrArg (fun v : Alphabet K 1 => v.val.coeff 0) h
  have h₁ := congrArg (fun v : Alphabet K 1 => v.val.coeff 1) h
  have h₂ := congrArg (fun v : Alphabet K 1 => v.val.coeff 2) h
  simp [scaled, coeff_C, coeff_C_mul, coeff_X_pow, -map_mul, -map_pow, hc] at h₀ h₁ h₂
  exact Prod.ext h₀ (Prod.ext h₁ h₂)

noncomputable def rowEquiv [Fintype K] (hc : c ≠ 0) : Row ≃ Alphabet K 1 :=
  Equiv.ofBijective (scaled e c) <| (Fintype.bijective_iff_injective_and_card _).mpr (by
    refine ⟨scaled_inj e c hc, ?_⟩
    rw [card_alphabet, ← Fintype.card_congr e.toEquiv]
    simp [Row])

noncomputable def colEquiv (hc : c ≠ 0) : Fin 5 ≃ K :=
  e.toEquiv.trans (Equiv.mulLeft₀ c hc)

theorem scaled_hit {D : K} (hc : c ≠ 0) (hD : D = 2*c^2) (x : Row) :
    lineHit (line D 1) (scaled e c x) = hit x := by
  have hmem : scaled e c x ∈ line D 1 ↔ x.1 + 2*x.2.2 = 0 ∧ x.2.1 = 0 := by
    rw [line, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a,ha⟩
      have h₀ := congrArg (fun v : Alphabet K 1 => v.val.coeff 0) ha
      have h₁ := congrArg (fun v : Alphabet K 1 => v.val.coeff 1) ha
      have h₂ := congrArg (fun v : Alphabet K 1 => v.val.coeff 2) ha
      simp [base, scaled, coeff_C, coeff_C_mul, coeff_X_pow, -map_mul, -map_pow, hc] at h₀ h₁ h₂
      refine ⟨e.injective (mul_left_cancel₀ (pow_ne_zero 2 hc) ?_), h₁⟩
      rw [map_add, map_mul, map_ofNat, map_zero, mul_zero, mul_add, ← h₀, h₂, hD]
      ring
    · rintro ⟨ha,hb⟩
      refine ⟨e x.2.2, Subtype.ext ?_⟩
      change (e x.2.2) • (X ^ 2 - C D) ^ 1 = _
      rw [pow_one, smul_eq_C_mul]
      simp only [scaled, eq_neg_of_add_eq_zero_left ha, hb, hD, map_neg, map_mul,
        map_zero, map_ofNat, mul_zero]
      ring
  simp only [lineHit, hit, marked, hmem]

end PhasePrices.Imaginary.Five
