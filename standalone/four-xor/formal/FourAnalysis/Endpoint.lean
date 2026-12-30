module

public import FourAnalysis.Graph

@[expose] public section

/-!
# Rigidity near the endpoint

The squared overlaps of Weyl translates satisfy a triangle inequality
after passing to the rank-one kernels. A dominant Fourier coefficient
then becomes unique for every shift, and the frequency graph is additive.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X : Type*} [Fintype X]

private def kernel (f : X → ℂ) (x y : X) : ℂ := f x * conj (f y)

private def distance (f g : X → ℂ) : ℝ :=
  𝔼 x, 𝔼 y, ‖kernel f x y - kernel g x y‖ ^ 2

private lemma kernel_inner (f g : X → ℂ) :
    (𝔼 x, 𝔼 y, (kernel f x y * conj (kernel g x y)).re) =
      ‖𝔼 x, f x * conj (g x)‖ ^ 2 := by
  rw [norm_mean_sq_eq]
  simp only [mean_re, kernel, map_mul, Complex.conj_conj]
  refine expect_congr rfl (fun x _ => expect_congr rfl (fun y _ => ?_))
  congr 1
  ring

private lemma kernel_norm (f : X → ℂ) :
    (𝔼 x, 𝔼 y, ‖kernel f x y‖ ^ 2) = (𝔼 x, ‖f x‖ ^ 2) ^ 2 := by
  rw [sq (𝔼 x, ‖f x‖ ^ 2), Fintype.expect_mul_expect]
  simp only [kernel, norm_mul, Complex.norm_conj, mul_pow]

private lemma distance_formula (f g : X → ℂ) :
    distance f g = (𝔼 x, ‖f x‖ ^ 2) ^ 2 + (𝔼 x, ‖g x‖ ^ 2) ^ 2 -
      2 * ‖𝔼 x, f x * conj (g x)‖ ^ 2 := by
  have he (u v : ℂ) : ‖u-v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * conj v).re := by
    simp only [Complex.sq_norm, Complex.normSq_sub]
  simp only [distance, he, expect_sub_distrib, expect_add_distrib, ← mul_expect,
    kernel_inner, kernel_norm]

private lemma distance_tri (f g h : X → ℂ) :
    distance f g ≤ 2 * distance f h + 2 * distance g h := by
  simp only [distance, mul_expect, ← expect_add_distrib]
  refine expect_le_expect (fun x _ => expect_le_expect (fun y _ => ?_))
  have he := norm_sub_le_norm_sub_add_norm_sub (kernel f x y) (kernel h x y) (kernel g x y)
  rw [norm_sub_rev (kernel h x y)] at he
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  nlinarith [sq_nonneg (‖kernel f x y - kernel h x y‖ - ‖kernel g x y - kernel h x y‖)]

variable [AddCommGroup X] {f : X → ℂ}

private lemma weyl_mean (f : X → ℂ) (u : Space X) :
    (𝔼 x, ‖weyl u f x‖ ^ 2) = 𝔼 x, ‖f x‖ ^ 2 := by
  simp only [weyl, norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one]
  exact Fintype.expect_equiv (Equiv.addRight u.1) _ _ (fun _ => rfl)

lemma amp_difference (hf : Bounded f) (u v : Space X) :
    2 * ‖amp u f f‖ ^ 2 + 2 * ‖amp v f f‖ ^ 2 - 3 ≤ ‖amp (u-v) f f‖ ^ 2 := by
  have hd := distance_tri (weyl u f) (weyl v f) f
  simp only [distance_formula, weyl_mean] at hd
  have hn : (𝔼 x, ‖f x‖ ^ 2) ^ 2 ≤ 1 :=
    pow_le_one₀ (expect_nonneg (fun _ _ => sq_nonneg _)) (mean_norm_sq_le_one hf)
  rw [← gram_norm]
  unfold amp
  linarith

lemma unique_peak (hf : Bounded f) (a : X) (ξ ψ : AddChar X ℂ)
    (hξ : 1/2 < ‖amp (a,ξ) f f‖ ^ 2) (hψ : 1/2 < ‖amp (a,ψ) f f‖ ^ 2) :
    ξ = ψ := by
  classical
  by_contra hn
  have he : (∑ φ ∈ ({ξ,ψ} : Finset (AddChar X ℂ)), ‖amp (a,φ) f f‖ ^ 2) ≤ 1 := by
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans ?_
    simp only [amp_freq, parseval]
    exact mean_norm_sq_le_one (hf.diff a)
  rw [sum_pair hn] at he
  linarith

theorem near_additive (hf : Bounded f) (hnear : 99/100 ≤ U3Power f) :
    ∃ σ : X →+ AddChar X ℂ, U3Power f ≤ 𝔼 a, ‖amp (a, σ a) f f‖ ^ 2 := by
  obtain ⟨ξ, hξ⟩ := maximize hf
  have hex (a : X) := exists_max_image univ
    (fun ψ : AddChar X ℂ => ‖amp (a,ψ) f f‖ ^ 2) univ_nonempty
  choose σ _ hσ using hex
  have hl (t : X) : 24/25 ≤ ‖amp (t, σ t) f f‖ ^ 2 := by
    let w := fun a => ‖amp (a,ξ a) f f‖ ^ 2
    have he (a : X) : 2 * w (a+t) + 2 * w a - 3 ≤ ‖amp (t,σ t) f f‖ ^ 2 := by
      have hd := amp_difference hf (a+t,ξ (a+t)) (a,ξ a)
      rw [Prod.mk_sub_mk, add_sub_cancel_left] at hd
      exact hd.trans (hσ _ _ (mem_univ _))
    have hh := expect_le univ_nonempty (fun a _ => he a)
    simp only [expect_sub_distrib, expect_add_distrib, ← mul_expect, Fintype.expect_const] at hh
    have hs : (𝔼 a, w (a+t)) = 𝔼 a, w a :=
      Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)
    rw [hs] at hh
    have hm : U3Power f ≤ 𝔼 a, w a := hξ
    linarith
  have ha (t a : X) : σ (t+a) = σ t + σ a := by
    have hd := amp_difference hf (t+a,σ (t+a)) (a,σ a)
    rw [Prod.mk_sub_mk, add_sub_cancel_right] at hd
    exact sub_eq_iff_eq_add.mp (unique_peak hf t (σ (t+a) - σ a) (σ t)
      (by linarith [hl (t+a), hl a]) (by linarith [hl t]))
  exact ⟨AddMonoidHom.mk' σ ha,
    hξ.trans (expect_le_expect (fun a _ => hσ a _ (mem_univ _)))⟩

end
end FourAnalysis.Inversion
