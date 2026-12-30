module
public import PriceImaginary.AffineFamily
public import PriceImaginary.Scaling
public import PriceImaginary.Transport

/-!
# Uniform first observation theorem for affine lists

This statement includes all the small fields and has no hypothesis on
the field other than its size, the row count and the nonsquare mark.
-/

@[expose] public section

namespace PhasePrices.Imaginary.Affine

open Complex

variable {K : Type*} [Field K] [Fintype K] {D : K} {s k : ℕ}

theorem five (hD : ¬ IsSquare D) (hsize : Fintype.card K = 5) :
    AtOrder D 1 3 := by
  let e : Five.F ≃+* K := ZMod.ringEquivOfPrime K (by decide) hsize
  obtain ⟨c,hc,he⟩ := Five.scale_exists e hD
  let f := Five.colEquiv e c hc
  let g := Five.rowEquiv e c hc
  have hletter (t : Fin 5) (x y : Five.Row) :
      letters (readout (s := 1)) (f t) (g x) = letters readout (f t) (g y) ↔
        Five.read t x = Five.read t y := by
    change letters readout (c * e t) (Five.scaled e c x) =
      letters readout (c * e t) (Five.scaled e c y) ↔ _
    rw [Five.scaled_value, Five.scaled_value, mul_right_inj' (pow_ne_zero 2 hc)]
    exact e.injective.eq_iff
  have hmark (x : Five.Row) : lineHit (line D 1) (g x) = Five.hit x :=
    Five.scaled_hit e c hc he x
  have hvalue := moment_transport f g hletter Five.test Five.test hmark
  refine ⟨Five.test ∘ f.symm, fun n hn => ⟨?_, ?_⟩⟩
  · intro h hh π τ
    have hm : Fintype.card (Fin h) * (2*1) < Fintype.card K := by
      rw [Fintype.card_fin, hsize]
      omega
    exact congrArg (fun z : ℂ => z ^ n)
      (moment_low id Function.injective_id (fun P : Alphabet K 1 => P.val)
        Subtype.val_injective bounded (letters readout) (fun _ _ => rfl)
        hm π τ (lineHit (line D 1)) I (-I))
  · rw [hvalue, hvalue]
    exact Five.test_all_powers hn

/-- Full affine lists over arbitrary finite fields. A single test
separates all positive powers and all lower-order tests agree. -/
theorem first (hD : ¬ IsSquare D) (hsize : Fintype.card K + 1 = 2*(s*k))
    (hk : 3 ≤ k) : AtOrder D s k := by
  by_cases h₅ : Fintype.card K = 5
  · have hs := Nat.mul_le_mul_left s hk
    have h₀ : 0 < s := by
      by_contra! he
      simp [Nat.eq_zero_of_le_zero he, h₅] at hsize
    have hs1 : s = 1 := by omega
    subst s
    have hk3 : k = 3 := by omega
    subst k
    exact five hD h₅
  · exact first_k hD hsize hk h₅

end PhasePrices.Imaginary.Affine
