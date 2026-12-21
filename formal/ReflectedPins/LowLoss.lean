import ReflectedPins.Backward

/-! Applying the one-step mass bound at p = 1, read backwards from the target column. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

theorem reversed (f : ℕ → ℝ) (u : ℕ) :
    seg (fun i => f (u-i)) 0 (u+1) = seg f 0 (u+1) := by
  unfold seg
  simp only [zero_add]
  simpa only [Nat.add_sub_cancel] using sum_range_reflect f (u+1)

namespace Band

variable {n p i j u k N K v : ℕ} {q E δ ε T : ℝ} (D : Band n p q E)

theorem steady_count (ht : 0 < T) (hu : u < n) (i : ℕ) :
    ((u+1:ℕ):ℝ) ≤ seg (D.B i) 0 (u+1)+seg (D.steady T i) 0 (u+1)+2*E*n/T := by
  have hh := sum_le_sum (s:=range (u+1)) fun j hj => show (1:ℝ) ≤
      D.B i j+D.steady T i j+flag (D.poor T) j by
    have hf : 0 ≤ flag (D.poor T) j := by unfold flag;split <;> norm_num
    have hs : 0 ≤ D.steady T i j := by unfold steady;split <;> norm_num
    have hb := (D.B_unit i j).1
    by_cases h : D.B i j = 1
    · linarith only [h,hf,hs]
    rcases le_or_gt (D.line j) T with hl|hl
    · have he : D.steady T i j = 1 := if_pos ⟨hl,D.B_zero h⟩
      linarith only [he,hb,hf]
    · have he : flag (D.poor T) j = 1 := if_pos
        (mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hj;omega),hl⟩)
      linarith only [he,hb,hs]
  rw [sum_const,card_range,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib] at hh
  unfold seg
  simp only [zero_add]
  apply hh.trans
  apply add_le_add le_rfl
  unfold flag
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact (Nat.cast_le.mpr (card_le_card (show (range (u+1)).filter (· ∈ D.poor T) ⊆
    D.poor T from fun _ hj => (mem_filter.mp hj).2))).trans (D.poor_count ht)

theorem low_loss (A : Plan 1 1 δ (1-δ)) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T) (hu : u < n)
    (ht : D.line u ≤ T) (hf : D.lowerDensity u δ) (hi : D.c u ≤ i) :
    δ*seg (D.B i) 0 (u+1) ≤
      seg (D.B i) 0 (u+1)+seg (D.low ε i) 0 (u+1)-((u+1:ℕ):ℝ)+
      A.cost n (turnCost n p K E T ε)+2*E*n/T := by
  have hw : δ*((u+1:ℕ):ℝ)+(1-δ)*seg (fun j => D.steady T i (u-j)) 0 (u+1) ≤
      seg (fun j => D.low ε i (u-j)) 0 (u+1)+A.cost (u+1) (turnCost n p K E T ε) :=
    (D.turn hK hε hu ht hi hd hf).whole A (Nat.succ_pos _)
  rw [reversed,reversed] at hw
  have he : A.cost (u+1) (turnCost n p K E T ε) ≤ A.cost n (turnCost n p K E T ε) :=
    add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) A.linear_pos.le) le_rfl
  have hs := mul_le_mul_of_nonneg_left (D.steady_count hT hu i) (sub_nonneg.mpr hd')
  have hc := mul_nonneg hd (show 0 ≤ 2*E*n/T by have := D.pay_pos; positivity)
  linarith only [hw,he,hs,hc]

end Band

end Shear

end ReflectedPins
