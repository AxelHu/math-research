import ReflectedPins.ShortLoss

/-! Sum the good and bad incidences at each threshold. The loss is linear in the number of marks. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

open Threshold

variable {n p b u v a j N K : ℕ} {q E δ ε T : ℝ} (R : Rows n p q E)

variable {d w : ℝ}


theorem column_income (hp : 0 ≤ rate p q) (hi : R.Integral) (hq : 0 < q)
    (A : Plan 1 1 d (1-d)) (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T)
    (hw : 0 ≤ w) (hW : reserve A n p K E T ε ≤ w*(w*n))
    (hL : R.top n ≤ 3*q/16*R.S.card) (i : ℕ) (hu : u ∈ R.S) :
    q*max (((min (later R.S u) (quota R.S.card) : ℕ):ℝ)-bound i*R.S.card) 0 ≤
      q*(∑ b ∈ R.lastRows, R.score b u i)+q*R.lost T u+q*R.short w u+4*(w*n) := by
  rw [mul_max_of_nonneg _ _ hq.le,mul_zero]
  apply max_le
  · have hh := mul_le_mul_of_nonneg_left (R.uncovered hu T i) hq.le
    linarith only [hh,R.charge_fails hp hi hq A hK hε hT hw hW hL i u]
  · have hs := sum_nonneg (s:=R.lastRows) (fun b _ => R.score_nn b u i)
    have := R.lost_nn u T
    have := R.short_nn w u
    positivity

def lossPerMark (q w : ℝ) (n : ℕ) := q+(2*q+4)*(w*n)

theorem threshold_income (hp : 0 ≤ rate p q) (hi : R.Integral) (hq : 0 < q)
    (A : Plan 1 1 d (1-d)) (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T)
    (hw : 0 ≤ w) (hW : reserve A n p K E T ε ≤ w*(w*n))
    (hL : R.top n ≤ 3*q/16*R.S.card) (hB : 2*E*n/T ≤ w*n) (i : ℕ) :
    q*(layer (bound i)*(R.S.card:ℝ)^2) ≤ q*R.income i+R.S.card*lossPerMark q w n := by
  let f (j : ℕ) := max (((min j (quota R.S.card) : ℕ):ℝ)-bound i*R.S.card) 0
  have hh := sum_le_sum (s:=R.S) (fun _ hu => R.column_income hp hi hq A hK hε hT hw hW hL i hu)
  rw [←mul_sum,show _ = ∑ j ∈ range R.S.card, f j from later_sum R.S f,
    sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
    sum_const,nsmul_eq_mul] at hh
  have hn : layer (bound i)*(R.S.card:ℝ)^2-R.S.card ≤ ∑ j ∈ range R.S.card, f j :=
    ramp_total R.S.card (bound_info i).1 (bound_info i).2.1
  unfold income lossPerMark
  linarith only [hh,mul_le_mul_of_nonneg_left hn hq.le,
    mul_le_mul_of_nonneg_left (R.total_lost hi hT hB hw) hq.le,
    mul_le_mul_of_nonneg_left (R.short_sum hw) hq.le]

theorem grid_income (hp : 0 ≤ rate p q) (hi : R.Integral) (hq : 0 < q)
    (A : Plan 1 1 d (1-d)) (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T)
    (hw : 0 ≤ w) (hW : reserve A n p K E T ε ≤ w*(w*n))
    (hL : R.top n ≤ 3*q/16*R.S.card) (hB : 2*E*n/T ≤ w*n) :
    q*(9/64+1/1000)*(R.S.card:ℝ)^2 ≤
      q*3/256*(∑ i ∈ range 64, R.income i)+R.S.card*lossPerMark q w n := by
  have hh := sum_le_sum (s:=range 64) (fun i _ => R.threshold_income hp hi hq A hK hε hT hw hW hL hB i)
  rw [←mul_sum,←sum_mul,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hh
  rw [Nat.cast_ofNat] at hh
  have hs := mul_le_mul_of_nonneg_left numerical_margin
    (mul_nonneg hq.le (sq_nonneg (R.S.card:ℝ)))
  have hd : 0 ≤ (R.S.card:ℝ)*lossPerMark q w n := by
    unfold lossPerMark
    positivity
  linarith only [hh,hs,hd]

end Rows

end ReflectedPins
