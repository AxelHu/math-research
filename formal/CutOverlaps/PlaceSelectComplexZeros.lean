import CutOverlaps.PlaceSelectComplexSeries

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate
namespace Twist

variable {t c d e : ℂ}

theorem pair_zero (large : 1 < ‖t‖) {i j : ℕ} (h : i ≠ j)
    (x : wave t c d e i = 0) (y : wave t c d e j = 0) :
    c + d*(t^i+t^j) = 0 := by
  have nt := norm_pos_iff.mp (zero_lt_one.trans large)
  have nei : t^i ≠ t^j := by
    intro eq
    have a := congrArg norm eq
    rw [norm_pow,norm_pow] at a
    exact h ((pow_right_strictMono₀ large).injective a)
  have scale (k : ℕ) (b : wave t c d e k = 0) : c*t^k + d*t^k*t^k + e = 0 := by
    have z := congrArg (fun w => w*t^k) b
    simp only [wave,add_mul,mul_assoc e,← mul_pow,inv_mul_cancel₀ nt,one_pow,
      mul_one,zero_mul] at z
    exact z
  apply mul_left_cancel₀ (sub_ne_zero.mpr nei)
  rw [mul_zero]
  linear_combination scale i x - scale j y

theorem sparse (large : 1 < ‖t‖) (nz : c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) (S : Finset ℕ) :
    (S.filter (fun i => wave t c d e i = 0)).card ≤ 2 := by
  by_contra! bad
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := Finset.two_lt_card.mp bad
  have a := (Finset.mem_filter.mp hi).2
  have u := pair_zero large ij a (Finset.mem_filter.mp hj).2
  have w := pair_zero large ik a (Finset.mem_filter.mp hk).2
  have dn : d = 0 := by
    by_contra nd
    have h : t^j = t^k := add_left_cancel (mul_left_cancel₀ nd
      (add_left_cancel (u.trans w.symm)))
    have z := congrArg norm h
    rw [norm_pow,norm_pow] at z
    exact jk ((pow_right_strictMono₀ large).injective z)
  rw [dn,zero_mul,add_zero] at u
  have nt := norm_pos_iff.mp (zero_lt_one.trans large)
  have en : e = 0 := by
    simpa [wave,u,dn,nt] using a
  simp [u,dn,en] at nz

end Twist

end CutOverlaps.PlaceSelect
