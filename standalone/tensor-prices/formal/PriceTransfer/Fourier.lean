module
public import PriceTransfer.Tail

@[expose] public section

/-!
# Fourier coefficients and multipliers for a finite abelian group

The physical measure is uniform, the measure on the genuine
character group is counting measure.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped ComplexConjugate BigOperators

variable {X : Type*} [AddCommGroup X] [Fintype X]

abbrev Dual (X : Type*) [AddCommGroup X] := AddChar X ℂ

/-- Normalized Fourier coefficients. -/
def fourier (f : X → ℂ) (χ : Dual X) : ℂ := 𝔼 x, f x * χ (-x)

lemma inversion (f : X → ℂ) (x : X) : ∑ χ, fourier f χ * χ x = f x := by
  classical
  simp only [fourier, expect_mul, ← expect_sum_comm, mul_assoc,
    ← AddChar.map_add_eq_mul, ← mul_sum, AddChar.sum_apply_eq_ite]
  rw [Fintype.expect_eq_sum_div_card]
  simp [neg_add_eq_zero, mul_ite, Fintype.card_ne_zero]

lemma parseval (f : X → ℂ) : ∑ χ, ‖fourier f χ‖ ^ 2 = 𝔼 x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hconj (χ : Dual X) :
      conj (fourier f χ) = 𝔼 x, χ x * conj (f x) := by
    simp [fourier, AddChar.map_neg_eq_conj, Fintype.expect_eq_sum_div_card, mul_comm]
  simp only [Complex.ofReal_sum, Complex.ofReal_expect, Complex.sq_norm,
    ← Complex.mul_conj, hconj, mul_expect, ← expect_sum_comm, ← mul_assoc, ← sum_mul,
    inversion]

lemma mean_square (f : X → ℂ) : ‖𝔼 x, f x‖ ^ 2 ≤ 𝔼 x, ‖f x‖ ^ 2 := by
  rw [← parseval]
  simpa [fourier] using (single_le_sum (f := fun χ => ‖fourier f χ‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ (0 : Dual X)))

lemma fourier_atom (χ ψ : Dual X) (a : ℂ) [DecidableEq (Dual X)] :
    fourier (fun x => a * χ x) ψ = if χ = ψ then a else 0 := by
  simp only [fourier, mul_assoc, ← AddChar.sub_apply, ← mul_expect,
    AddChar.expect_eq_ite, sub_eq_zero]
  split <;> simp

/-- Fourier multiplier, with no reality or positivity restrictions. -/
def multiplier (m : Dual X → ℂ) (f : X → ℂ) (x : X) : ℂ :=
  ∑ χ, m χ * fourier f χ * χ x

lemma fourier_multiplier (m : Dual X → ℂ) (f : X → ℂ) (ψ : Dual X) :
    fourier (multiplier m f) ψ = m ψ * fourier f ψ := by
  classical
  change (𝔼 x, (∑ χ, m χ * fourier f χ * χ x) * ψ (-x)) = _
  simp only [sum_mul, expect_sum_comm]
  change ∑ χ, fourier (fun x => m χ * fourier f χ * χ x) ψ = _
  simp [fourier_atom]

lemma multiplier_one (f : X → ℂ) : multiplier (fun _ => 1) f = f := by
  funext x
  simp [multiplier, inversion]

lemma multiplier_sum {I : Type*} [Fintype I] (m : Dual X → ℂ)
    (χ : I → Dual X) (a : I → ℂ) (x : X) :
    multiplier m (fun y => ∑ i, a i * χ i y) x = ∑ i, m (χ i) * a i * χ i x := by
  classical
  have hp (ψ : Dual X) : fourier (fun y => ∑ i, a i * χ i y) ψ =
      ∑ i, if χ i = ψ then a i else 0 := by
    simp only [← fourier_atom, fourier, sum_mul, expect_sum_comm]
  unfold multiplier
  simp only [hp, mul_sum, sum_mul]
  rw [sum_comm]
  simp [mul_ite, ite_mul]

lemma multiplier_energy (m : Dual X → ℂ) (f : X → ℂ) :
    (𝔼 x, ‖multiplier m f x‖ ^ 2) = ∑ ψ, ‖m ψ‖ ^ 2 * ‖fourier f ψ‖ ^ 2 := by
  simp only [← parseval, fourier_multiplier, norm_mul, mul_pow]

end
end PhasePrices.Transfer
