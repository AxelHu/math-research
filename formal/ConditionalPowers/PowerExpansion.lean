import ConditionalPowers.Operator
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Taking a power of the Fourier amplitude expands it over independent
prefix copies; bounded weights are dominated pointwise by the original
unweighted product weights, including at exact collisions. -/
noncomputable section
namespace ConditionalPowers.PowerExpansion
open Finset
variable {I G : Type*} [Fintype I] [AddCommMonoid G]

def powerWeight (p : I → ℝ) {n : ℕ} (v : Fin n → I) : ℝ := ∏ j, p (v j)
def powerAmplitude (p : I → ℝ) (f : I → ℂ) {n : ℕ} (v : Fin n → I) : ℂ :=
  ∏ j, (p (v j) : ℂ)*f (v j)
def powerPosition (Z : I → G) {n : ℕ} (v : Fin n → I) : G := ∑ j, Z (v j)

/-- A weighted character raised to an integer power is the character
of the sum of independent copies with the product amplitudes. -/
theorem character_power (χ : Multiplicative G →* ℂ) (p : I → ℝ) (f : I → ℂ)
    (Z : I → G) (n : ℕ) :
    (∑ i, (p i : ℂ)*f i*χ (Multiplicative.ofAdd (Z i)))^n =
      ∑ v : Fin n → I, powerAmplitude p f v * χ (Multiplicative.ofAdd (powerPosition Z v)) := by
  classical
  calc
    _ = ∏ _j : Fin n, ∑ i, (p i : ℂ)*f i*χ (Multiplicative.ofAdd (Z i)) := by simp
    _ = ∑ v : Fin n → I, ∏ j : Fin n, (p (v j) : ℂ)*f (v j)*
        χ (Multiplicative.ofAdd (Z (v j))) := Fintype.prod_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro v _
      rw [powerAmplitude,powerPosition,Finset.prod_mul_distrib,←map_prod]
      congr 1

omit [Fintype I] in
/-- The product amplitude is dominated by the product probability
for every tuple separately. -/
theorem norm_powerAmplitude_le (p : I → ℝ) (f : I → ℂ)
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, ‖f i‖ ≤ 1) {n : ℕ} (v : Fin n → I) :
    ‖powerAmplitude p f v‖ ≤ powerWeight p v := by
  rw [powerAmplitude,powerWeight,norm_prod]
  apply Finset.prod_le_prod
  · exact fun j _ => norm_nonneg _
  · intro j _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hp _)]
    exact mul_le_of_le_one_right (hp _) (hf _)

omit [Fintype I] in
/-- The total variation of any merged collection of product amplitudes
is bounded by the unweighted probability of that same collection.
In particular, coincident positions can be grouped without losing the
small-ball domination. -/
theorem merged_power_amplitude_bound (p : I → ℝ) (f : I → ℂ)
    (hp : ∀ i, 0 ≤ p i) (hf : ∀ i, ‖f i‖ ≤ 1)
    {n : ℕ} (S : Finset (Fin n → I)) :
    ‖∑ v ∈ S, powerAmplitude p f v‖ ≤ ∑ v ∈ S, powerWeight p v :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => norm_powerAmplitude_le p f hp hf v)

end ConditionalPowers.PowerExpansion
