import ReflectedPins.PairRows

/-! The finite strengthened near comparison at every marked endpoint. The lower endpoint is unrestricted. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

variable {n p b v r i j k : ℕ} {q E C ρ : ℝ} (R : Rows n p q E)

theorem flag_sum (j : ℕ) : (∑ k ∈ range j, flag R.S k) = R.M j := by
  have hh : (range j).filter (· ∈ R.S) = R.S.filter (· < j) := by
    ext i
    simp only [mem_filter,mem_range,and_comm]
  unfold flag M
  rw [←sum_filter,hh,sum_const,nsmul_eq_mul,mul_one]

theorem marker_pairs (b j : ℕ) :
    seg (R.markers b) 0 (2*j) = 2*∑ i ∈ range j, flag R.S (b-i) := by
  induction j with
  | zero => simp [seg_zero]
  | succ j ih =>
    rw [Nat.mul_succ,seg_add,ih,zero_add,sum_range_succ]
    have hh : seg (R.markers b) (2*j) 2 = 2*flag R.S (b-j) := by
      simp only [seg,markers,sum_range_succ,sum_range_zero,add_zero,zero_add,
        show 2*j/2=j by omega,show (2*j+1)/2=j by omega,two_mul (flag R.S (b-j))]
    rw [hh,mul_add]

theorem active_count (hb : b ∈ R.S) (hv : v ≤ b) :
    2*(R.M b-R.M v) ≤ seg (R.markers b) 0 (2*(b-v)) := by
  have hh := reverse_cut (m:=b) (k:=b-v) (flag R.S) (by omega)
  rw [Nat.sub_sub_self hv,shift_sum,shift_sum,R.flag_sum,R.flag_sum] at hh
  rw [R.marker_pairs]
  have hu : flag R.S b = 1 := if_pos hb
  have ht : flag R.S v ≤ 1 := by unfold flag;split <;> norm_num
  linarith only [hh,hu,ht]

theorem count_ceiling (hv : v ≤ b) :
    R.X (2*b)-R.X (2*v)+seg (R.c b) 0 (2*(b-v)) ≤ (p:ℝ)*(2*(b-v):ℕ) := by
  have hh := reverse_cut (m:=2*b) (k:=2*(b-v)) R.x (by omega)
  rw [show 2*b-2*(b-v)=2*v by omega] at hh
  have hu := sum_le_sum (s:=range (2*(b-v))) fun i _ => R.rank (2*b-i)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hu
  unfold X seg c
  simp only [zero_add]
  linarith only [hh,hu]

theorem improved (A : Plan p r q ρ) (hi : R.Integral) (hρ : 0 ≤ ρ)
    (hb : b ∈ R.S) (hv : v ≤ b) (h : b ≤ 2*v) :
    R.z v + rate p q*((b:ℝ)-v) + 2*ρ*(R.M b-R.M v) ≤ R.z b+A.cost n E := by
  have h₀ : 0 ≤ A.cost n E := add_nonneg
    (mul_nonneg A.linear_pos.le (Nat.cast_nonneg _))
    (mul_nonneg (by linarith only [A.constant_pos]) R.pos.le)
  rcases hv.eq_or_lt with he|he
  · rw [he]
    linarith only [h₀]
  have hs : q*(2*(b-v):ℕ)+ρ*seg (R.markers b) 0 (2*(b-v)) ≤
      seg (R.c b) 0 (2*(b-v))+A.cost (2*(b-v)) E :=
    (R.band hi hb h).whole A (by omega)
  have hl : A.cost (2*(b-v)) E ≤ A.cost n E := by
    apply add_le_add _ le_rfl
    exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (show 2*(b-v) ≤ n by have := R.stop b hb;omega)) A.linear_pos.le
  have hw := R.count_ceiling hv
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hv] at hs hw
  unfold z rate
  linarith only [hw,hs,hl,mul_le_mul_of_nonneg_left (R.active_count hb hv) hρ]

end Rows

end ReflectedPins
