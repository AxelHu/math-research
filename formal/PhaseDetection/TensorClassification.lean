import PhaseDetection.TensorRelabel

/-!
# Classification under arbitrary grouped local unitaries

Here the hypotheses on observations have disappeared. The left side of
each theorem is the existence of local matrices with orthonormal columns.
The right side involves only the original one-copy readouts.
-/

namespace PhaseDetection.Tensor

open Glue

variable {p : ℕ} [Fact p.Prime] {V J : Type*} [AddCommGroup V] [Module (ZMod p) V]
variable [Fintype V] [Fintype J] [Nonempty J]
variable {L : J → V →ₗ[ZMod p] ZMod p} {ψ : AddChar (ZMod p) ℂ}
variable {Q R : QuadraticForm (ZMod p) V}

variable (hinj : ∀ x y, (∀ j, L j x = L j y) → x = y)
    (hdim : 2 ≤ Module.finrank (ZMod p) V) (hc : Connected L)
    (hodd : Odd p) (hψ : ψ.IsPrimitive)

include hinj hdim hc hodd hψ

/-- Odd grouped local-unitary classification. -/
theorem grouped_odd_iff (D : Type*) [Fintype D] (h : Odd (Fintype.card D)) :
    Grouped D L ψ R Q ↔
    ∃ u : ZMod p, u ≠ 0 ∧ Local.Products L (ψ ∘ (R - u^2 • Q)) := by
  constructor
  · intro hLU
    apply (compare_odd hinj hdim hc hodd hψ h).mp
    exact fun _ _ π τ => (hLU.moment_pow_eq π τ).symm
  · rintro ⟨u, hu, hfac⟩
    exact convert_square D hu hfac

/-- Positive even grouped local-unitary classification. -/
theorem grouped_even_iff (D : Type*) [Fintype D] [Nonempty D] (h : Even (Fintype.card D)) :
    Grouped D L ψ R Q ↔
    ∃ u : ZMod p, u ≠ 0 ∧ Local.Products L (ψ ∘ (R - u • Q)) := by
  constructor
  · intro hLU
    apply (compare_even hinj hdim hc hodd hψ h Fintype.card_ne_zero).mp
    exact fun _ _ π τ => (hLU.moment_pow_eq π τ).symm
  · rintro ⟨u, hu, hfac⟩
    exact convert_even D h hu hfac

/-- Ordinary complex observations up to the two-block bound decide
grouped local-unitary equivalence for every odd number of copies. -/
theorem grouped_odd_iff_agree (D : Type*) [Fintype D] (h : Odd (Fintype.card D)) :
    Grouped D L ψ R Q ↔ Agree L ψ Q R (complexBound L) id :=
  (grouped_odd_iff hinj hdim hc hodd hψ D h).trans
    (compare_complex hinj hdim hc hodd hψ).symm

/-- Absolute values of the original moments decide grouped local-unitary
equivalence for every positive even number of copies. -/
theorem grouped_even_iff_agree (D : Type*) [Fintype D] [Nonempty D]
    (h : Even (Fintype.card D)) :
    Grouped D L ψ R Q ↔ Agree L ψ Q R (absoluteBound L) (‖·‖) :=
  (grouped_even_iff hinj hdim hc hodd hψ D h).trans
    (compare_absolute hinj hdim hc hodd hψ).symm

end PhaseDetection.Tensor
