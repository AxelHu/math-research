module

public import FourAnalysis.Frequency
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import FourAnalysis.Energy

@[expose] public section

/-!
# Fourier inversion, Parseval, and the Gowers cube average
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X : Type*} [AddCommGroup X] [Fintype X]

lemma inversion (f : X → ℂ) (x : X) :
    (∑ ξ : AddChar X ℂ, freq f ξ * ξ x) = f x := by
  classical
  simp only [freq, expect_mul]
  rw [← expect_sum_comm]
  calc
    _ = 𝔼 y, f y * ∑ ξ : AddChar X ℂ, ξ (x-y) := by
      refine expect_congr rfl (fun y _ => ?_)
      rw [mul_sum]
      refine sum_congr rfl (fun ξ _ => ?_)
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
      ring
    _ = _ := by
      simp only [AddChar.sum_apply_eq_ite, sub_eq_zero, Fintype.expect_eq_sum_div_card,
        mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
      exact mul_div_cancel_right₀ _ (by positivity)

lemma parseval (f : X → ℂ) : (∑ ξ : AddChar X ℂ, ‖freq f ξ‖ ^ 2) = 𝔼 x, ‖f x‖ ^ 2 := by
  have he : (𝔼 x, f x * conj (f x)) =
      ∑ ξ : AddChar X ℂ, freq f ξ * conj (freq f ξ) := by
    conv_lhs =>
      enter [2, x, 1]
      rw [← inversion f x]
    simp only [sum_mul, expect_sum_comm]
    refine sum_congr rfl (fun ξ _ => ?_)
    change _ = freq f ξ * conj (𝔼 x, f x * conj (ξ x))
    rw [mean_conj, mul_expect]
    refine expect_congr rfl (fun x _ => ?_)
    rw [map_mul, Complex.conj_conj]
    ring
  simpa only [mean_re, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] using (congrArg Complex.re he).symm

lemma correlation_energy (f g : X → ℂ) :
    (𝔼 t, ‖corr f g t‖ ^ 2) =
      ∑ ξ : AddChar X ℂ, ‖freq f ξ‖ ^ 2 * ‖freq g ξ‖ ^ 2 := by
  rw [← parseval]
  simp only [freq_corr, norm_mul, Complex.norm_conj, mul_pow]

lemma cube_energy (f : X → ℂ) :
    U3Power f = 𝔼 a, ∑ ξ : AddChar X ℂ, (‖amp (a,ξ) f f‖ ^ 2) ^ 2 := by
  rw [U3Power, mean_re]
  refine expect_congr rfl (fun a _ => ?_)
  rw [double_difference, correlation_energy]
  simp only [amp_freq, sq]

lemma mass_all {f : X → ℂ} (hf : Bounded f) :
    mass univ f ≤ Fintype.card X := by
  rw [mass, Fintype.sum_prod_type]
  simp only [amp_freq, parseval]
  refine (sum_le_card_nsmul univ _ 1 (fun a _ => mean_norm_sq_le_one (hf.diff a))).trans ?_
  simp

lemma correlation_large {f g : X → ℂ} (hg : Bounded g) :
    ∃ ξ : AddChar X ℂ, (𝔼 t, ‖corr f g t‖ ^ 2) ≤ ‖freq f ξ‖ ^ 2 := by
  obtain ⟨ξ, -, hξ⟩ := exists_max_image univ
    (fun ξ : AddChar X ℂ => ‖freq f ξ‖ ^ 2) univ_nonempty
  refine ⟨ξ, ?_⟩
  rw [correlation_energy]
  calc
    _ ≤ ∑ ψ : AddChar X ℂ, ‖freq f ξ‖ ^ 2 * ‖freq g ψ‖ ^ 2 :=
      sum_le_sum (fun ψ hψ => mul_le_mul_of_nonneg_right (hξ ψ hψ) (sq_nonneg _))
    _ ≤ _ := by
      rw [← mul_sum, parseval]
      exact mul_le_of_le_one_right (sq_nonneg _) (mean_norm_sq_le_one hg)

end
end FourAnalysis.Inversion
