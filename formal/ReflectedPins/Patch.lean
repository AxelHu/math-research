import ReflectedPins.Levels

/-! Closing the regular interval at an actual marked point in the last child block. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

namespace Band

variable {n p i j k a b l L r H : ℕ} {q E δ τ ρ : ℝ} (D : Band n p q E)

structure Patch (a H l : ℕ) (δ : ℝ) : Prop where
  count : 1 ≤ δ^2*H
  size : 0 < l
  wide : Wide E δ (H*l)
  fit : a+3*(H*l) ≤ n
  even : flat (p+1) D.signal (δ^2) a (3*H) l

namespace Patch

variable {D} (T : D.Patch a H l δ)
include T

theorem eq_flat (h : 8*δ ≤ D.density a (H*l)) : D.Local a (H*l) δ := by
  refine ⟨T.wide,T.fit,h,?_,?_⟩
  · intro t ht ht'
    have hh := T.even.moving T.size (Nat.zero_lt_succ p) (D.signals 0) T.count ht
      (by rwa [Nat.mul_assoc])
    simpa only [density,signal,if_pos rfl,Nat.mul_assoc] using hh
  · intro i hi t ht ht'
    have hh := T.even.moving T.size (Nat.succ_lt_succ hi) (D.signals (i+1))
      T.count ht (by rwa [Nat.mul_assoc])
    simpa only [level,signal,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,Nat.mul_assoc] using hh

theorem contact_end (h : 8*δ ≤ D.density a (H*l)) :
    ∃ j, j < a+3*(H*l) ∧ a+3*(H*l) ≤ j+l ∧ D.P j = 1 := by
  have hh : 0 < H*l := Nat.cast_pos.mp T.wide.length
  have he : 0 < 3*H := by have := Nat.pos_of_mul_pos_right hh;omega
  let J := 3*H-1
  have hj : J+1=3*H := Nat.sub_add_cancel he
  have hw : a+J*l+l=a+3*(H*l) := by
    rw [add_assoc,←Nat.succ_mul,Nat.succ_eq_add_one,hj,Nat.mul_assoc]
  have hf := T.even 0 (Nat.zero_lt_succ p) J (by omega)
  simp [signal,Nat.mul_assoc] at hf
  have hpos : 0 < mean D.P (a+J*l) l := by
    unfold density at h
    linarith only [h,T.wide.pos,(abs_le.mp hf).1,mul_le_mul_of_nonneg_left
      T.wide.tiny T.wide.pos.le]
  have hu : 0 < seg D.P (a+J*l) l := by
    rw [←mean_scale _ _ T.size]
    exact mul_pos hpos (Nat.cast_pos.mpr T.size)
  by_contra! bad
  have hz : seg D.P (a+J*l) l = 0 := by
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    exact (D.binary (a+J*l+i)).resolve_right (bad (a+J*l+i) (by omega) (by omega))
  exact hu.ne hz.symm

theorem paid_end (h : 8*δ ≤ D.density a (H*l)) :
    D.balance (a+3*(H*l)) ≤ D.U (a+3*(H*l))+3*E+p*l := by
  obtain ⟨j,hj,hw,hp⟩ := T.contact_end h
  have h₁ := D.active_at (hj.trans_le T.fit) hp
  have h₂ := D.step hj.le
  have h₃ := D.mono hj.le
  have h₄ : ((a+3*(H*l):ℕ):ℝ) ≤ ((j+l:ℕ):ℝ) := Nat.cast_le.mpr hw
  rw [Nat.cast_add j l] at h₄
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg (α:=ℝ) p)]

end Patch
end Band

end Shear

end ReflectedPins
