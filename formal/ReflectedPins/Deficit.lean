import ReflectedPins.LowLevels

/-! Uniform prefix deficit at a low reflected column, with every rank and all errors included. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

def layerLoss {δ : ℝ} (A : Plan 1 1 δ (1-δ)) (n p K : ℕ) (E T ε : ℝ) :=
  A.cost n (turnCost n p K E T ε)+2*E*n/T+2*E/ε

def debt {δ : ℝ} (A : Plan 1 1 δ (1-δ)) (n p K : ℕ) (E T ε : ℝ) :=
  p*layerLoss A n p K E T ε + ε*n + 3*E

namespace Band

variable {n p i j u k N K v : ℕ} {q E δ ε T : ℝ} (D : Band n p q E)

theorem all_levels (A : Plan 1 1 δ (1-δ)) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T) (hu : u < n)
    (ht : D.line u ≤ T) (hf : D.lowerDensity u δ) (i : ℕ) :
    δ*(seg (D.B i) 0 (u+1) - D.B i u*((u+1:ℕ):ℝ)) ≤
      seg (D.B i) 0 (u+1)+seg (D.low ε i) 0 (u+1)-((u+1:ℕ):ℝ)+
      layerLoss A n p K E T ε := by
  unfold layerLoss
  have hE := D.pay_pos
  by_cases h : D.B i u = 1
  · have hh : 0 ≤ A.cost n (turnCost n p K E T ε)+2*E*n/T := by
      have h' : 0 ≤ turnCost n p K E T ε := by unfold turnCost;positivity
      have h'' := A.cover n h'
      exact add_nonneg (h'.trans h'') (by positivity)
    rw [h,one_mul]
    linarith only [hh,D.cheaper hε hu i,
      mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr (seg_unit (D.B_unit i) 0 (u+1)))]
  · have hn : D.B i u = 0 := if_neg fun he => h (if_pos he)
    rw [hn,zero_mul,sub_zero]
    linarith only [D.low_loss A hd hd' hK hε hT hu ht hf (D.B_zero h),
      div_nonneg (show (0:ℝ) ≤ 2*E by positivity) hε.le]

theorem budget (j : ℕ) (hj : j ≤ n) (hn : 0 < n) :
    q*j ≤ seg D.c 0 j+3*E := by
  have hh := D.row 0 hn D.start
  simp only [Nat.sub_zero,zero_add] at hh
  have hv : (∑ k ∈ range j, (D.α k-D.c k)) ≤ 2*E :=
    (sum_le_sum (fun k _ => le_max_left (D.α k-D.c k) 0)).trans
      ((sum_le_sum_of_subset_of_nonneg (range_mono hj)
        (fun _ _ _ => le_max_right _ _)).trans hh)
  rw [sum_sub_distrib] at hv
  unfold seg
  simp only [zero_add]
  linarith only [hv,D.floor j hj]

theorem lower_deficit (A : Plan 1 1 δ (1-δ)) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hK : 0 < K) (hε : 0 < ε) (hT : 0 < T) (hu : u < n)
    (ht : D.line u ≤ T) (hf : D.lowerDensity u δ) :
    δ*(q-D.c u)*((u+1:ℕ):ℝ) ≤ seg D.c 0 (u+1)-seg D.α 0 (u+1)+
      debt A n p K E T ε := by
  have hs := sum_le_sum (s:=range p) fun i _ => D.all_levels A hd hd' hK hε hT hu ht hf i
  rw [←mul_sum,sum_sub_distrib,←sum_mul,D.B_layers,D.layers,sum_add_distrib,
    sum_sub_distrib,sum_add_distrib,D.layers,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul] at hs
  have hh := mul_le_mul_of_nonneg_left (D.budget _ hu (by omega)) hd
  have he := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu) hε.le
  unfold debt
  linarith only [hs,hh,he,D.sum_low hε (u+1),mul_le_mul_of_nonneg_right hd' D.pay_pos.le]

end Band

end Shear

end ReflectedPins
