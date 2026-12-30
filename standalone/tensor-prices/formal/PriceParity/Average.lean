module
public import PriceParity.Gram

@[expose] public section

/-!
# Cancellation of the pushforward of a biadditive map
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

variable {G A B R P : Type*} [AddCommGroup G] [Fintype A] [Fintype B] [Fintype R]
    [AddCommGroup R] [Fintype P]

theorem compare_averages (f : P → R →+ G) (h₀ : ∃ p, f p = 0) (u : A → G) (v : B → G)
    (h : ∀ k : G → ℤ, (∑ i, ∑ p, average (f p) k (u i)) =
      ∑ j, ∑ p, average (f p) k (v j)) :
    ∀ k : G → ℤ, (∑ i, k (u i)) = ∑ j, k (v j) := by
  classical
  let w := Sum.elim (fun _ : A => (1 : ℤ)) (fun _ : B => (-1 : ℤ))
  have he (k : G → ℤ) :
      (∑ i, w i * ∑ p, average (f p) k (Sum.elim u v i)) = 0 := by
    rw [Fintype.sum_sum_type]
    simp [w,h]
  intro k
  have hh := average_injective f h₀ (Sum.elim u v) w he k
  rw [Fintype.sum_sum_type] at hh
  simpa [w,← sub_eq_add_neg,sub_eq_zero] using hh


end
end PhasePrices.Parity
