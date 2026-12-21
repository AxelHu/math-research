import ReflectedPins.Patch

/-! The gain on a regular block is small at both high and low marker densities. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

def patchCost (p δ : ℝ) := (10+10*p)*δ

namespace Band

variable {n p i j k a b l L r H : ℕ} {q E δ τ ρ : ℝ} (D : Band n p q E)

namespace Patch

variable {D} (T : D.Patch a H l δ)
include T

theorem boundary :
    3*E+p*l ≤ (1+p)*δ*((3*(H*l):ℕ):ℝ) := by
  have hh : 1 ≤ δ*H := T.count.trans (mul_le_mul_of_nonneg_right
    (by linarith only [mul_le_mul_of_nonneg_left T.wide.tiny T.wide.pos.le])
    (Nat.cast_nonneg _))
  have hw := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) l)
  have hv := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α:=ℝ) p)
  have he := T.wide.pay
  push_cast at he ⊢
  linarith only [he,hv,mul_nonneg (Nat.cast_nonneg (α:=ℝ) p)
    (Nat.cast_nonneg (α:=ℝ) l)]

theorem high_cost (h : 8*δ ≤ D.density a (H*l)) (hr : (r:ℝ)-1+(p+3)*δ < q)
    (hρ : ρ ≤ r-q) : mean (D.gain ρ) a (3*(H*l)) ≤ (4+9*p)*δ := by
  have hh := (T.eq_flat h).capacity hr hρ
  have hl : 0 < 3*(H*l) := Nat.mul_pos (by decide) (Nat.cast_pos.mp T.wide.length)
  unfold density at hh
  rw [add_mul,mul_assoc ρ,mean_scale _ _ hl] at hh
  have hu := T.paid_end h
  have hv := D.lower (show a ≤ n by have := T.fit;omega)
  unfold balance at hu hv
  rw [seg_add,zero_add,Nat.cast_add] at hu
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hl : 0 < ((3*(H*l):ℕ):ℝ))
  rw [mean_scale _ _ hl,D.gain_sum]
  linarith only [T.boundary,hu,hv,hh]

theorem low_cost (h : D.density a (H*l) < 8*δ) (hρ : ρ ≤ 1) :
    mean (D.gain ρ) a (3*(H*l)) ≤ 8*δ := by
  have hl : 0 < 3*(H*l) := Nat.mul_pos (by decide) (Nat.cast_pos.mp T.wide.length)
  apply le_trans _ h.le
  unfold density
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hl : 0 < ((3*(H*l):ℕ):ℝ))
  rw [mean_scale _ _ hl,mean_scale _ _ hl,D.gain_sum]
  linarith only [mul_le_mul_of_nonneg_right hρ (seg_nn D.activity a (3*(H*l))),
    D.mono (Nat.le_add_right a (3*(H*l)))]

theorem score_bound (hr : (r:ℝ)-1+(p+3)*δ < q) (hρ : ρ ≤ r-q) (hρ' : ρ ≤ 1)
    (ht : δ*((p+1:ℕ):ℝ) ≤ 1) :
    score (p+1) D.signal (D.gain ρ) δ a (3*H*l) ≤ patchCost p δ := by
  rw [Nat.mul_assoc]
  have hu := (D.field hρ' T.wide.pos ht).bonus a (3*(H*l))
  push_cast at hu
  unfold patchCost
  have hp := mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) T.wide.pos.le
  rcases le_or_gt (8*δ) (D.density a (H*l)) with h|h
  · linarith only [hu,hp,T.wide.pos,T.high_cost h hr hρ]
  · linarith only [hu,hp,T.wide.pos,T.low_cost h hρ']

end Patch
end Band

end Shear

end ReflectedPins
