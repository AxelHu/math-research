import LatticeRead.Monotone

/-! # The limiting tail inherits both secant bounds -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section PeriodicGrid

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {h : ℝ} {B : ℝ → ℝ}

namespace Controlled
variable (w : Walk p m) (H : Controlled p m h B)
include w H

theorem shifted (x : ℝ) : limitAt h B (x+h) = limitAt h B x + h := by
  have hc := ((H.limit w x).comp
    (tendsto_atTop_add_const_right atTop (1:ℤ) tendsto_id)).add_const h
  apply tendsto_nhds_unique (H.limit w (x+h))
  apply hc.congr'
  filter_upwards with n
  simp only [sample,Function.comp_def,id_eq,Int.cast_add,Int.cast_one,add_mul,one_mul]
  rw [show x + (n * h + h) = x + h + n*h by ring]
  ring

theorem periodic : Function.Periodic (fun x ↦ limitAt h B x - x) h := by
  intro x
  dsimp only
  rw [H.shifted w]
  ring

theorem increment (x s : ℝ) :
    Tendsto (fun n : ℤ ↦ B (x + n*h + s) - B (x + n*h)) atTop
      (𝓝 (limitAt h B (x+s) - limitAt h B x)) := by
  apply ((H.limit w (x+s)).sub (H.limit w x)).congr'
  filter_upwards with n
  simp only [sample]
  rw [add_right_comm x s]
  ring

end Controlled

end PeriodicGrid

section Secants

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {h : ℝ} {B : ℝ → ℝ}
variable {C H : ℝ → ℝ}

structure Secants (C H : ℝ → ℝ) : Prop where
  pos : ∀ x, 0 ≤ H x
  lower : ∀ x, ∀ s : ℝ, 0 ≤ s →
    (exp s - 1) * H (x+s) ≤ exp s * (C (x+s) - C x)
  upper : ∀ x, ∀ s : ℝ, 0 ≤ s →
    C (x+s) - C x ≤ (exp s - 1) * H x

namespace Secants
variable (hS : Secants C H)
include hS

theorem mono : Monotone C := by
  intro x y he
  have hh := hS.lower x (y-x) (sub_nonneg.mpr he)
  rw [add_sub_cancel] at hh
  apply sub_nonneg.mp
  exact nonneg_of_mul_nonneg_right
    ((mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (sub_nonneg.mpr he)))
      (hS.pos _)).trans hh) (exp_pos _)

theorem decay : Antitone (fun x ↦ exp (-x) * H x) := by
  intro x y hxy
  rcases hxy.eq_or_lt with rfl|hxy
  · exact le_rfl
  have ha := hS.lower x (y-x) (sub_nonneg.mpr hxy.le)
  have hb := hS.upper x (y-x) (sub_nonneg.mpr hxy.le)
  rw [add_sub_cancel] at ha hb
  have ht : H y ≤ exp (y-x) * H x := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (one_lt_exp_iff.mpr (sub_pos.mpr hxy)))
    rw [mul_left_comm]
    exact ha.trans (mul_le_mul_of_nonneg_left hb (exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left ht (exp_pos (-y)).le).trans_eq ?_
  rw [← mul_assoc,← exp_add,show -y+(y-x) = -x by ring]

lemma right (x : ℝ) : ContinuousWithinAt C (Ici x) x := by
  have hl : Tendsto (fun y : ℝ ↦ (exp (y-x) - 1) * H x + C x) (𝓝[≥] x) (𝓝 (C x)) := by
    have hc : Tendsto (fun y ↦ y) (𝓝[≥] x) (𝓝 x) := continuousWithinAt_id
    simpa only [Function.comp_def,sub_self,exp_zero,zero_mul,zero_add] using
      (((((Real.continuous_exp.tendsto _).comp (hc.sub_const x)).sub_const 1).mul_const (H x)).add_const (C x))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact hS.mono hy
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hm := hS.upper x (y-x) (sub_nonneg.mpr hy)
  rw [add_sub_cancel] at hm
  exact sub_le_iff_le_add.mp hm

end Secants

end Secants

section SmallPart

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {h : ℝ} {B : ℝ → ℝ}
variable {C H : ℝ → ℝ}

lemma small_part (w : Walk p m) (hh : 0 < h) (g : Controlled p m h C)
    (s : Secants C H) (he : ∀ t, C t = B t + H t)
    (hb : Below p m h B) (hm : Monotone B) (hr : ∀ t, ContinuousWithinAt B (Ici t) t) :
    Controlled p m h B := by
  refine ⟨hb,fun x ↦ ?_,hm,hr⟩
  have hl := g.increment w (x-h) h
  rw [g.shifted w (x-h),add_sub_cancel_left] at hl
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr hh)
  let R := exp h * (h+1) / (exp h - 1)
  have ht : ∀ᶠ n : ℤ in atTop, H (x+n*h) ≤ R := by
    filter_upwards [hl.eventually_lt_const (lt_add_one h)] with n hn
    have hv := s.lower (x-h+n*h) h hh.le
    have hz := hv.trans (mul_le_mul_of_nonneg_left hn.le (exp_pos _).le)
    rw [show x-h+n*h+h = x+n*h by ring,mul_comm] at hz
    exact (le_div_iff₀ hp).mpr hz
  obtain ⟨K,hK⟩ := g.bounded x
  refine ⟨K+R,?_⟩
  filter_upwards [ht,hK] with n hn hk
  rw [sample,he,abs_le] at hk
  rw [sample,abs_le]
  have hp' := s.pos (x+n*h)
  constructor <;> linarith only [hk,hp',hn]

end SmallPart

section Extract

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {h : ℝ} {B : ℝ → ℝ}
variable {C H : ℝ → ℝ}

def coefficient (h : ℝ) (C B : ℝ → ℝ) (x : ℝ) := limitAt h C x - limitAt h B x

structure Data (p : L → ℝ) (m : L → ℤ) (h : ℝ) (C H B : ℝ → ℝ) : Prop where
  walk : Walk p m
  span : 0 < h
  cap : Controlled p m h C
  small : Controlled p m h B
  bounds : Secants C H
  split : ∀ t, C t = B t + H t

namespace Data
variable (A : Data p m h C H B)
include A

theorem tail (x : ℝ) :
    Tendsto (fun n : ℤ ↦ H (x+n*h)) atTop (𝓝 (coefficient h C B x)) := by
  apply ((A.cap.limit A.walk x).sub (A.small.limit A.walk x)).congr'
  filter_upwards with n
  rw [sample,sample,A.split]
  ring

theorem right (x : ℝ) : ContinuousWithinAt (coefficient h C B) (Ici x) x :=
  (A.cap.right_limit A.walk x).sub (A.small.right_limit A.walk x)

theorem periodic : Function.Periodic (coefficient h C B) h := by
  intro x
  simp only [coefficient,A.cap.shifted A.walk,A.small.shifted A.walk]
  ring

theorem inherited : Secants (limitAt h C) (coefficient h C B) := by
  have he (x s : ℝ) : Tendsto (fun n : ℤ ↦ H (x+n*h+s)) atTop
      (𝓝 (coefficient h C B (x+s))) := by
    simp_rw [add_right_comm x _ s]
    exact A.tail _
  constructor
  · exact fun x ↦ ge_of_tendsto' (A.tail x) (fun _ ↦ A.bounds.pos _)
  · exact fun x s hs ↦ le_of_tendsto_of_tendsto'
      ((he x s).const_mul (exp s - 1)) ((A.cap.increment A.walk x s).const_mul (exp s))
      (fun _ ↦ A.bounds.lower _ s hs)
  · exact fun x s hs ↦ le_of_tendsto_of_tendsto'
      (A.cap.increment A.walk x s) ((A.tail x).const_mul (exp s - 1))
      (fun _ ↦ A.bounds.upper _ s hs)

end Data

end Extract

end LatticeRead
end
