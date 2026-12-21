import CutOverlaps.OddsTail

/-! The expected square-root odds are controlled by
the square root of a two-draw tail, without normalising
the source weights. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Odds

variable {Ω : Type*} [Fintype Ω] {M : ℝ}

theorem estimate (w U F : Ω → ℝ) (pos : ∀ x, 0 ≤ w x)
    (m : 0 < M) (total : ∑ x, w x = M)
    (low : ∀ x, ∑ y ∈ univ.filter (fun y => U y ≤ U x), w y ≤ F x)
    (top : ∀ x, F x ≤ M) :
    ∑ x, w x*root M (F x) ≤ 3*Real.sqrt (2*deficit w F M) := by
  let T := univ.filter (fun x => F x < M/2)
  have bound := mul_le_mul_of_nonneg_left (quantile w U F pos low T) (Real.sqrt_nonneg M)
  rw [show Real.sqrt M*(2*Real.sqrt (∑ x ∈ T, w x)) =
    2*Real.sqrt (M*∑ x ∈ T, w x) by rw [Real.sqrt_mul m.le]; ring] at bound
  have cut := bound.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (minor w F pos top)) zero_le_two)
  have nn (x) : 0 ≤ F x := (sum_nonneg (fun y _ => pos y)).trans (low x)
  have h := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left
    (compare_root m (nn x) (top x)) (pos x)
  refine h.trans ?_
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero]
  have second : (∑ x, if F x < M/2 then w x*(Real.sqrt M / Real.sqrt (F x)) else 0)
      ≤ 2*Real.sqrt (2*deficit w F M) := by
    refine le_trans (le_of_eq ?_) cut
    rw [←sum_filter,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  linarith only [major w F pos m total top,second]

end CutOverlaps.Dictionary.Odds
