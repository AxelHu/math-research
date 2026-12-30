module

public import FourAnalysis.Weyl

@[expose] public section

/-!
# Finite Fourier calculus for shift correlations

We use the normalization in which the Fourier coefficients are
averages, so Parseval is a sum over all frequencies.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X : Type*} [AddCommGroup X] [Fintype X]

def freq (f : X → ℂ) (ξ : AddChar X ℂ) : ℂ := 𝔼 x, f x * conj (ξ x)

def corr (f g : X → ℂ) (t : X) : ℂ := 𝔼 x, f (x+t) * conj (g x)

lemma amp_freq (f : X → ℂ) (t : X) (ξ : AddChar X ℂ) :
    amp (t, ξ) f f = freq (diff t f) ξ := by
  unfold amp freq
  refine expect_congr rfl (fun x _ => ?_)
  simp only [weyl, diff]
  ring

lemma freq_corr (f g : X → ℂ) (ξ : AddChar X ℂ) :
    freq (corr f g) ξ = freq f ξ * conj (freq g ξ) := by
  unfold freq corr
  conv_lhs => simp only [expect_mul]
  rw [mean_conj]
  rw [Fintype.expect_mul_expect, expect_comm, expect_comm
    (f := fun x y => f x * conj (ξ x) * conj (g y * conj (ξ y)))]
  refine expect_congr rfl (fun y _ => ?_)
  rw [← mean_shift (fun x => f x * conj (ξ x) * conj (g y * conj (ξ y))) y]
  refine expect_congr rfl (fun t _ => ?_)
  simp only [add_comm t y, AddChar.map_add_eq_mul, map_mul, Complex.conj_conj]
  calc
    _ = (f (y+t) * conj (g y) * conj (ξ t)) * (ξ y * conj (ξ y)) := by
      rw [char_cancel, mul_one]
    _ = _ := by ring

lemma double_difference (f : X → ℂ) :
    (𝔼 b, 𝔼 c, 𝔼 x, diff c (diff b f) x).re = 𝔼 b, ‖corr f f b‖ ^ 2 := by
  rw [mean_re]
  refine expect_congr rfl (fun b _ => ?_)
  refine (shift_square (AddMonoidHom.id X) (diff b f)).symm.trans ?_
  have he (x : X) : (𝔼 h, diff b f (x + (AddMonoidHom.id X) h)) = corr f f b := by
    simp only [AddMonoidHom.id_apply, add_comm x]
    exact mean_shift (diff b f) x
  simp_rw [he, Fintype.expect_const]

lemma freq_bound {f : X → ℂ} (hf : Bounded f) (ξ : AddChar X ℂ) :
    ‖freq f ξ‖ ≤ 1 := by
  apply Bounded.mean
  intro x
  rw [norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one]
  exact hf x

lemma diff_freq_bound {f : X → ℂ} (hf : Bounded f) (a : X) (ξ : AddChar X ℂ) :
    ‖freq (diff a f) ξ‖ ^ 2 ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) (freq_bound (hf.diff a) ξ)

lemma quadratic_char (ξ : AddChar X ℂ) : Quadratic (fun x => ξ x) := by
  have h (a : X) : diff a (fun x => ξ x) = fun _ => ξ a := by
    funext x
    rw [diff, AddChar.map_add_eq_mul, mul_comm (ξ x), mul_assoc, char_cancel, mul_one]
  refine ⟨ξ.norm_apply, ?_⟩
  intro a b c x
  rw [h]
  simp only [diff, char_cancel, map_one, one_mul]

lemma mean_norm_sq_le_one {f : X → ℂ} (hf : Bounded f) : (𝔼 x, ‖f x‖ ^ 2) ≤ 1 :=
  expect_le univ_nonempty (fun x _ => pow_le_one₀ (norm_nonneg _) (hf x))

end
end FourAnalysis.Inversion
