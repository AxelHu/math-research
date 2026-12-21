import ReflectedPins.ReserveChoice

/-! From the two-measure estimate at the last mark to a finite endpoint bound. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

namespace Joint

variable {p n : ℕ} {q s t E w : ℝ} {R : Rows n p q E} (J : R.Joint s t)

def remainder (q w E : ℝ) (n : ℕ) :=
  2*markError q w E n+(10+9*q/16)*E

def linearFactor (q : ℝ) := 400*(4*q+5)+(10+9*q/16)

theorem decay (hq : 0 ≤ q) (hE : 1 ≤ E) (he : E ≤ w*n) :
    remainder q w E n ≤ linearFactor q*(w*n) := by
  unfold remainder linearFactor markError lossPerMark
  linarith only [he,mul_le_mul_of_nonneg_left he hq,mul_le_mul_of_nonneg_left (hE.trans he) hq]

include J

theorem finite_linear (A : Tuning p w) (hw : 0 < w) (hE : E ≤ A.δ*n)
    (ht : (p:ℝ)/2 ≤ t) (hq : 0 < q) (hp : 0 ≤ rate p q) (hi : R.Integral) :
    critical (p+1) s t (3*q/16)*n ≤ linearFactor q*(w*n) := by
  obtain ⟨hn,he,hW,hB⟩ := A.control R.size hE
  apply le_trans _ (decay hq.le R.size he)
  have hc : 0 ≤ 3*q/16 := by positivity
  have hh := mul_le_mul_of_nonneg_left J.amount hc
  by_cases hs : R.S.Nonempty
  · let b := R.S.max' hs
    have hb : b ∈ R.S := max'_mem _ hs
    have hmax (i : ℕ) (h : i ∈ R.S) : i ≤ b := le_max' R.S i h
    have h := R.final_mark hp hi hq A.A A.width A.cutoff (mul_pos A.time hn)
      hw.le hW hB hb hmax
    have h₂ := J.tail (R.stop b hb) (fun i h => by have := hmax i h;omega)
    rw [Nat.cast_mul,Nat.cast_ofNat] at h₂
    have hl : 0 ≤ (n:ℝ)-2*b := sub_nonneg.mpr (by exact_mod_cast R.stop b hb)
    have hu := mul_nonneg hp hl
    unfold rate at hu
    unfold z at h
    unfold critical remainder
    linarith only [J.source,h,h₂,hu,hh]
  · have h := J.amount
    rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero] at h hh
    have hl := mark_error_pos hq.le hw.le R.pos.le n
    unfold critical remainder
    linarith only [h,hh,hl,R.pos,mul_le_mul_of_nonneg_right ht hn.le]

end Joint

end Rows

end ReflectedPins
