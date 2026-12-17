import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! No positivity assumption on the Fourier coefficients: the conditioning
calculation uses the real part of a product of complex numbers. -/

namespace PeakFlat

open Finset

theorem phases {I : Type*} (s : Finset I) (a b : I → ℂ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i-b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    let A := ∏ j ∈ s, a j
    let B := ∏ j ∈ s, b j
    have hB : ‖B‖ ≤ 1 := by
      dsimp [B]
      rw [norm_prod]
      exact prod_le_one (fun _ _ => norm_nonneg _) (fun j _ => hb j)
    calc
      _ = ‖(a i-b i)*B + a i*(A-B)‖ := by dsimp [A,B];congr 1;ring
      _ ≤ ‖(a i-b i)*B‖ + ‖a i*(A-B)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hB)
          ((mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans ih)

theorem block_mean {I : Type*} [Fintype I] (z : I → ℂ) {θ δ : ℝ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hz : ∀ i, ‖z i‖ ≤ 1)
    (h : ∀ i, ‖z i-(θ:ℂ)‖ ≤ δ)
    (hδ : (Fintype.card I:ℝ)*δ ≤ θ^(Fintype.card I)/3) :
    2*θ^(Fintype.card I)/3 ≤ (∏ i, z i).re := by
  have hn : ‖(θ:ℂ)‖ ≤ 1 := by rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hθ]
  have b := (phases univ z (fun _ => (θ:ℂ)) hz (fun _ => hn)).trans
    (sum_le_sum (fun i _ => h i))
  rw [prod_const,card_univ,sum_const,card_univ,nsmul_eq_mul] at b
  have lo := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (b.trans hδ))
  rw [Complex.sub_re,← Complex.ofReal_pow, Complex.ofReal_re] at lo
  linarith only [lo]

theorem loss {x y ε : ℝ} (hy : -1 ≤ y) (hd : |x-y| ≤ ε) :
    (1-ε)*(1+y/2) ≤ 1+x/2 := by
  have hε := (abs_nonneg _).trans hd
  linarith only [(abs_le.mp hd).1,mul_le_mul_of_nonneg_left hy hε]

theorem compensate {b ε : ℝ} (hb : b ≤ 1) (he : 0 ≤ ε) (h : 16*ε ≤ b) :
    1+b/4 ≤ (1-ε)*(1+b/3) := by
  linarith only [mul_le_mul_of_nonneg_left hb he,h]

/-- The finite stopping estimate from a blockwise conditional lower bound. -/
theorem block_growth {I : Type*} [Fintype I]
    (w : I → ℝ) (Z : ℕ → I → ℝ)
    (h : ∑ i, w i*Z 0 i = 1) {t : ℝ} (ht : 0 ≤ t)
    (step : ∀ j, t * (∑ i, w i*Z j i) ≤ ∑ i, w i*Z (j+1) i)
    (n : ℕ) : t^n ≤ ∑ i, w i*Z n i := by
  induction n with
  | zero => exact le_of_eq (by rw [pow_zero,h])
  | succ j ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih ht).trans (step j)

end PeakFlat
