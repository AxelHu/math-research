import CutOverlaps.HeatRow

/-! A finite positive kernel is bounded below on any one mesh cube.
We retain the full frequency sum in the expansion. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

variable {K : Type*} [Fintype K] {M : ℕ}

abbrev Cube (K : Type*) (M : ℕ) := K → Fin M

def freq (u : Cube K M) (j : K) : ℝ := (u j).val

def arg (t y : K → ℝ) := ∑ j, t j*y j

def kernel (M : ℕ) (y : K → ℝ) :=
  ‖∑ u : Cube K M, wave (arg (freq u) y)‖^2

theorem kernel_product (M : ℕ) (y : K → ℝ) :
    kernel M y = ∏ j, ‖∑ a : Fin M, wave ((a.val:ℝ)*y j)‖^2 := by
  have h : (∑ u : Cube K M, wave (arg (freq u) y)) =
      ∏ j, ∑ a : Fin M, wave ((a.val:ℝ)*y j) := by
    simp only [arg,wave_sum,freq]
    exact (Fintype.prod_sum (fun j (a : Fin M) => wave ((a.val:ℝ)*y j))).symm
  rw [kernel,h,norm_prod,prod_pow]

theorem band {z : ℝ} (hz : |(M:ℝ)*z| ≤ 1) :
    (M:ℝ)/2 ≤ ‖∑ a : Fin M, wave ((a.val:ℝ)*z)‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.re_sum]
  have hb (a : Fin M) : (1:ℝ)/2 ≤ (wave ((a.val:ℝ)*z)).re := by
    rw [wave,Complex.exp_ofReal_mul_I_re]
    have bd : |(a.val:ℝ)*z| ≤ 1 := by
      rw [abs_mul,Nat.abs_cast] at hz ⊢
      exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a.isLt.le)
        (abs_nonneg _)) hz
    have hs := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr bd
    rw [sq_abs,one_pow] at hs
    linarith [Real.one_sub_sq_div_two_le_cos (x := (a.val:ℝ)*z)]
  refine le_trans ?_ (sum_le_sum (s := univ) fun a _ => hb a)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

theorem thick {y : K → ℝ} (h : ∀ j, |(M:ℝ)*y j| ≤ 1) :
    ((M:ℝ)^2/4)^Fintype.card K ≤ kernel M y := by
  rw [kernel_product,←card_univ,←prod_const]
  refine prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
  have b := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr (band (h j))
  linarith

theorem kernel_expand (M : ℕ) (y : K → ℝ) :
    kernel M y = ∑ u : Cube K M, ∑ v : Cube K M,
      (wave (arg (freq u-freq v) y)).re := by
  rw [kernel,square_re,map_sum,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [show arg (freq u-freq v) y = arg (freq u) y - arg (freq v) y from by
    simp only [arg,Pi.sub_apply,sub_mul,sum_sub_distrib],wave_sub]

end CutOverlaps.Dictionary.Packet
