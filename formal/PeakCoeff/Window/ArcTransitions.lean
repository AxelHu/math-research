import PeakCoeff.Window.Upper
import PeakCoeff.Digits.AlternatingLaw

/-! An invariant orbit supported on the closed arc may visit the
extra endpoint. Such a visit is preperiodic and has zero mass. -/

noncomputable section
namespace PeakWindow
open PeakDigits Real Set

def Follows (s : ℕ) (x y : ℝ) : Prop :=
  ∃ k : ℤ,(s:ℝ)*x+π=y+(k:ℝ)*(2*π)

def deviation (s : ℕ) (x : ℝ) := abs (|x|-contact s)

theorem follows (s : ℕ) (x : ℝ) : Follows s x (PeakDigits.circleMap s x) := by
  exact ⟨winding (s*x+π),by unfold PeakDigits.circleMap principal; ring⟩

theorem Follows.reflect {s : ℕ} {x y : ℝ} (h : Follows s x y) : Follows s (-x) (-y) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨1-k,?_⟩
  push_cast
  linarith only [hk]

theorem deviation_zero {s : ℕ} {x : ℝ} : deviation s x=0 ↔ |x|=contact s :=
  abs_eq_zero.trans sub_eq_zero

variable {s : ℕ} (hs : 3≤s) {x y : ℝ}
include hs

theorem in_arc (hx : x∈arc s) (hy : y∈arc s) (h : Follows s x y) :
    y=s*x+π ∨ y=s*x-π := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨hl,hu⟩ := down_mem hs hx
  have ha := contact_le hs
  have hb := contact_pos s
  have hc := left_bound hs
  have hn : 0≤k := by
    by_contra! hneg
    have he : (k:ℝ)≤ -1 := by exact_mod_cast (show k≤ -1 by omega)
    linarith only [hk,hl,ha,hy.2,pi_pos,mul_le_mul_of_nonneg_right he pi_pos.le]
  have hp : k≤1 := by
    by_contra! hpos
    have he : (2:ℝ)≤(k:ℝ) := by exact_mod_cast (show 2≤k by omega)
    linarith only [hk,hu,hb,hc,hy.1,pi_pos,mul_le_mul_of_nonneg_right he pi_pos.le]
  interval_cases k
  · left
    simpa using hk.symm
  · right
    norm_num at hk
    linarith

theorem arc_sign (hx : x∈arc s) (hy : y∈arc s) (h : Follows s x y) :
    x≤ -contact s ∨ 0<x := by
  rcases in_arc hs hx hy h with he|he
  · left
    apply le_of_mul_le_mul_left _ (positive hs)
    linarith only [he,hy.2,contact_eq s]
  · right
    apply pos_of_mul_pos_right _ (positive hs).le
    linarith only [he,hy.1,left_bound hs]

theorem expands (hx : x∈arc s) (hy : y∈arc s) (h : Follows s x y)
    (hy' : y≤ -contact s ∨ 0<y) (hc : |y|=contact s → |x|=contact s) :
    deviation s y = (s:ℝ)*deviation s x := by
  have hp := positive hs
  have ha := contact_pos s
  rcases in_arc hs hx hy h with he|he
  · have hl : x≤ -contact s := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [he,hy.2,contact_eq s]
    rcases hy' with hneg|hpos
    · have hk : y= -contact s := by linarith only [he,(down_mem hs hx).1,hneg]
      have hz : |y|=contact s := by rw [hk,abs_neg,abs_of_pos ha]
      rw [deviation_zero.mpr hz,deviation_zero.mpr (hc hz),mul_zero]
    · rw [deviation,deviation,abs_of_pos hpos,abs_of_nonpos (by linarith : x≤0),
        show y-contact s = -((s:ℝ)*(-x-contact s)) by linarith only [he,contact_eq s],
        abs_neg,abs_mul,abs_of_pos hp]
  · have hl : 0<x := by
      apply pos_of_mul_pos_right _ hp.le
      linarith only [he,hy.1,left_bound hs]
    have ht : y<0 := by
      linarith only [he,mul_le_mul_of_nonneg_left hx.2 hp.le,contact_eq s,ha]
    rw [deviation,deviation,abs_of_neg ht,abs_of_pos hl,
      show -y-contact s = -((s:ℝ)*(x-contact s)) by linarith only [he,contact_eq s],
      abs_neg,abs_mul,abs_of_pos hp]

end PeakWindow
