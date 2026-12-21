import ReflectedPins.GridTotal

/-! Finite two-measure conclusion, uniform even for arbitrarily sparse marks or no marks. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

open Threshold

variable {n p b u v a j N K : ℕ} {q E δ ε T : ℝ} (R : Rows n p q E)

variable {d w : ℝ}


def markError (q w E : ℝ) (n : ℕ) := 200*(q+E+lossPerMark q w n)

theorem mark_error_pos (hq : 0 ≤ q) (hw : 0 ≤ w) (hE : 0 ≤ E) (n : ℕ) :
    0 ≤ markError q w E n := by unfold markError lossPerMark; positivity

theorem sparse_marks (hp : 0 ≤ rate p q) (hi : R.Integral) (hq : 0 < q)
    (A : Plan 1 1 d (1-d)) (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T)
    (hw : 0 ≤ w) (hW : reserve A n p K E T ε ≤ w*(w*n))
    (hL : R.top n ≤ 3*q/16*R.S.card) (hB : 2*E*n/T ≤ w*n) :
    3*q/16*R.S.card ≤ markError q w E n := by
  rcases eq_zero_or_pos R.S.card with h|h
  · rw [h,Nat.cast_zero,mul_zero]
    exact mark_error_pos hq.le hw R.pos.le _
  have hh := R.grid_income hp hi hq A hK hε hT hw hW hL hB
  have ht := mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ 3*(R.S.card:ℝ)/4)
  have hs : q*(R.S.card:ℝ)^2/1000 ≤ (R.S.card:ℝ)*(q+E+lossPerMark q w n) := by
    linarith only [ht,hL,hh,R.total_payment,mul_nonneg hq.le
      (Nat.cast_nonneg (α:=ℝ) R.S.card)]
  unfold markError
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr h : (0:ℝ) < R.S.card)
  linarith only [hs,mul_nonneg hq.le (sq_nonneg (R.S.card:ℝ))]

theorem two_measures (hp : 0 ≤ rate p q) (hi : R.Integral) (hq : 0 < q)
    (A : Plan 1 1 d (1-d)) (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T)
    (hw : 0 ≤ w) (hW : reserve A n p K E T ε ≤ w*(w*n))
    (hB : 2*E*n/T ≤ w*n) :
    3*q/16*R.S.card ≤ R.top n+markError q w E n := by
  rcases le_total (R.top n) (3*q/16*R.S.card) with hL|hL
  · exact le_add_of_nonneg_of_le (R.top_nonneg _) (R.sparse_marks hp hi hq A hK hε hT hw hW hL hB)
  exact le_add_of_le_of_nonneg hL (mark_error_pos hq.le hw R.pos.le n)

theorem final_mark (hp : 0 ≤ rate p q) (hi : R.Integral) (hq : 0 < q)
    (A : Plan 1 1 d (1-d)) (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T)
    (hw : 0 ≤ w) (hW : reserve A n p K E T ε ≤ w*(w*n))
    (hB : 2*E*n/T ≤ w*n) (hb : b ∈ R.S) (hs : ∀ v ∈ R.S, v ≤ b) :
    3*q/16*R.S.card ≤ R.z b+2*E+markError q w E n :=
  (R.two_measures hp hi hq A hK hε hT hw hW hB).trans
    (add_le_add (R.last_top hp hb hs) le_rfl)

end Rows

end ReflectedPins
