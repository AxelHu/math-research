import ReflectedPins.LowLoss

/-! Summing the binary lower bound across all integer ranks, including the levels below the last capacity. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

namespace Band

variable {n p i j u k N K v : ℕ} {q E δ ε T : ℝ} (D : Band n p q E)

theorem low_layers (hε : 0 < ε) (j : ℕ) :
    (∑ i ∈ range p, D.low ε i j) ≤ p-D.α j+ε := by
  let r := ⌈D.α j-ε⌉₊
  have h : r ≤ p := Nat.ceil_le.mpr (by linarith only [hε,(D.unit j).2])
  have hs := sum_le_sum (s:=range p) fun i _ => show
      D.low ε i j+(if i < r then 1 else 0) ≤ 1 by
    split
    · rename_i hi
      have he := Nat.lt_ceil.mp hi
      have hh : ¬D.α j ≤ i+ε := by linarith only [he]
      simp [low,hh]
    · unfold low
      split <;> norm_num
  have hf : (range p).filter (fun i => i < r) = range r := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [sum_add_distrib,←sum_filter,hf,sum_const,sum_const,card_range,card_range,
    nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at hs
  have hr : D.α j-ε ≤ r := Nat.le_ceil _
  linarith only [hs,hr]

theorem sum_low (hε : 0 < ε) (N : ℕ) :
    (∑ i ∈ range p, seg (D.low ε i) 0 N) ≤ p*(N:ℝ)-seg D.α 0 N+ε*N := by
  have hh := sum_le_sum (s:=range N) fun j _ => D.low_layers hε j
  rw [sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul] at hh
  unfold seg
  rw [sum_comm]
  simp only [zero_add]
  linarith only [hh]

theorem cheaper (hε : 0 < ε) (hu : u < n) (i : ℕ) :
    ((u+1:ℕ):ℝ) ≤ seg (D.B i) 0 (u+1)+seg (D.low ε i) 0 (u+1)+2*E/ε := by
  have hr := D.row 0 (by omega) D.start
  simp only [Nat.sub_zero,zero_add] at hr
  have hc : (∑ j ∈ range (u+1), max (D.α j-D.c j) 0) ≤ 2*E :=
    (sum_le_sum_of_subset_of_nonneg (range_mono hu) (fun _ _ _ => le_max_right _ _)).trans hr
  have hh := sum_le_sum (s:=range (u+1)) fun j _ => show (1:ℝ) ≤
      D.B i j+D.low ε i j+max (D.α j-D.c j) 0/ε by
    have hv := div_nonneg (le_max_right (D.α j-D.c j) 0) hε.le
    have hb := (D.B_unit i j).1
    unfold low
    split
    · linarith only [hv,hb]
    · rename_i he
      by_cases h : D.B i j = 1
      · linarith only [hv,h]
      have hw : 1 ≤ max (D.α j-D.c j) 0/ε := (le_div_iff₀ hε).mpr
        (le_max_of_le_left (by linarith only [lt_of_not_ge he,D.B_zero h]))
      linarith only [hw,hb]
  rw [sum_const,card_range,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib] at hh
  unfold seg
  simp only [zero_add]
  apply hh.trans
  simp only [div_eq_mul_inv,←sum_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (by positivity))

end Band

end Shear

end ReflectedPins
