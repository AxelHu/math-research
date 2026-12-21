import ReflectedPins.Plan

/-! The interval estimate at arbitrary lengths, including nondivisible lengths and intervals shorter than the regularization scale. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

namespace Band

variable {n p i j k a b l L r H : ℕ} {q E δ τ ρ : ℝ} (D : Band n p q E)

variable (A : Plan p r q ρ)

theorem tiled (fit : A.width*l ≤ n) (hw : 8*E ≤ A.δ^4*l) :
    seg (D.gain ρ) 0 (A.width*l) ≤ patchCost p A.δ*(A.width*l:ℕ) := by
  have hl : 0 < l := Nat.cast_pos.mp (pos_of_mul_pos_right
    (show 0 < A.δ^4*l by linarith only [hw,D.size]) (pow_nonneg A.pos.le _))
  have hp := Nat.mul_pos A.width_pos hl
  rw [←mean_scale _ _ hp]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  by_contra! he
  have hb : patchCost p A.δ < score (p+1) D.signal (D.gain ρ) A.δ 0 (A.width*l) :=
    he.trans_le (le_add_of_nonneg_right
      (mul_nonneg A.pos.le (sum_nonneg fun _ _ => sq_nonneg _)))
  have hf := D.field A.unit A.pos A.small
  have hh := hf.descent (a:=0) (pow_pos A.pos 2)
    (Nat.mul_pos (by decide : 0 < 3) A.count_pos) hl A.J
    (A.height.trans_le (le_add_of_nonneg_left (A.linear_pos.trans hb).le))
  obtain ⟨b,w,_,hv,hs,hflat,hscore⟩ := hh
  have hw' : Wide E A.δ (A.H*w) :=
    ⟨A.pos,A.tiny,D.size,hw.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hv.trans (Nat.le_mul_of_pos_left _ A.count_pos)))
      (pow_nonneg A.pos.le _))⟩
  have hx : D.Patch b A.H w A.δ := by
    rw [zero_add] at hs
    refine ⟨A.count,hl.trans_le hv,hw',?_,hflat⟩
    rw [←Nat.mul_assoc]
    exact hs.trans fit
  exact hb.not_ge (hscore.trans (hx.score_bound A.enough A.bulk A.unit A.small))

theorem gain_cost : seg (D.gain ρ) 0 n ≤ patchCost p A.δ*n+A.constant*E := by
  let l := n/A.width
  let w := A.width
  have hw : 0 < w := A.width_pos
  have hf : w*l ≤ n := Nat.mul_div_le n w
  have he : n < w*(l+1) := by
    rw [Nat.mul_comm w,←Nat.div_lt_iff_lt_mul hw]
    exact Nat.lt_succ_self _
  have hc : (n:ℝ) < ((w*(l+1):ℕ):ℝ) := Nat.cast_lt.mpr he
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hc
  have hh : (w:ℝ) ≤ A.constant*E := A.constant_lower.trans
    (le_mul_of_one_le_right A.constant_pos.le D.size)
  rcases le_or_gt (8*E) (A.δ^4*l) with ha|ha
  · have hs := D.tiled A hf ha
    have h₀ := seg_add (D.gain ρ) 0 (w*l) (n-w*l)
    rw [Nat.add_sub_of_le hf,zero_add] at h₀
    have ht := D.gain_bound A.unit (w*l) (n-w*l)
    rw [Nat.cast_sub hf] at ht
    have hm := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hf) A.linear_pos.le
    rw [Nat.cast_mul] at hs ht hm
    change seg (D.gain ρ) 0 (w*l) ≤ patchCost p A.δ*(w*l:ℝ) at hs
    linarith only [h₀,hs,ht,hm,hc,hh]
  · have h₁ : (l:ℝ) ≤ (8/A.δ^4)*E := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ (pow_pos A.pos 4)).mpr (by rw [mul_comm];exact ha.le)
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add h₁ D.size) (Nat.cast_nonneg (α:=ℝ) w)
    have h₃ := D.gain_bound A.unit 0 n
    have h₄ := mul_nonneg A.linear_pos.le (Nat.cast_nonneg (α:=ℝ) n)
    change _ ≤ _+(w:ℝ)*(1+8/A.δ^4)*E
    linarith only [h₂,hc,h₃,h₄]

theorem whole (A : Plan p r q ρ) (hn : 0 < n) :
    q*n+ρ*seg D.P 0 n ≤ seg D.c 0 n+A.cost n E := by
  have hs := D.gain_cost A
  rw [D.gain_sum,zero_add,D.finish] at hs
  have hh := D.active_at hn D.start
  unfold balance at hs hh
  rw [seg_zero,Nat.cast_zero,mul_zero] at hh
  unfold Plan.cost
  linarith only [hs,hh]

end Band

end Shear

end ReflectedPins
