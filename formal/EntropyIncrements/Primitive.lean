import EntropyIncrements.Profile
import EntropyIncrements.Integral

/-!
# Finite mass through primitives on the line

Only finite-interval integration is used here. A continuous function
bounded between zero and the full entropy derivative has an increasing
bounded primitive. Its two endpoint limits give its total mass.
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

structure Primitive (f : ℝ → ℝ) (m : ℝ) where
  F : ℝ → ℝ
  derivative : ∀ t, HasDerivAt F (f t) t
  start : Tendsto F atBot (𝓝 0)
  finish : Tendsto F atTop (𝓝 m)

def Profile.primitive {H : ℝ} (A : Profile H) : Primitive A.f H :=
  ⟨A.F,A.df,A.start,A.finish⟩

namespace Primitive

variable {m n : ℝ} {f g : ℝ → ℝ} (A : Primitive f m)

def shift (d : ℝ) : Primitive (fun t => f (t+d)) m where
  F := fun t => A.F (t+d)
  derivative := fun t => by
    simpa only [Function.comp_def,mul_one] using
      (A.derivative (t+d)).comp t ((hasDerivAt_id' t).add_const d)
  start := A.start.comp (tendsto_atBot_add_const_right atBot d tendsto_id)
  finish := A.finish.comp (tendsto_atTop_add_const_right atTop d tendsto_id)

def reflect : Primitive (fun t => f (-t)) m where
  F := fun t => m - A.F (-t)
  derivative := fun t => by
    simpa only [Function.comp_def,mul_neg,mul_one,neg_neg] using
      ((A.derivative (-t)).comp t (hasDerivAt_id' t).neg).const_sub m
  start := by
    simpa only [sub_self] using
      (tendsto_const_nhds (x := m)).sub (A.finish.comp tendsto_neg_atBot_atTop)
  finish := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := m)).sub (A.start.comp tendsto_neg_atTop_atBot)

def divide (c : ℝ) : Primitive (fun t => f t/c) (m/c) where
  F := fun t => A.F t/c
  derivative := fun t => (A.derivative t).div_const _
  start := by simpa only [zero_div] using A.start.div_const c
  finish := A.finish.div_const c

include A in
theorem le (B : Primitive g n) (hf : ∀ t, f t ≤ g t) : m ≤ n := by
  have hm : Monotone (fun t => B.F t - A.F t) :=
    monotone_of_hasDerivAt_nonneg
      (fun t => (B.derivative t).fun_sub (A.derivative t))
      (fun t => sub_nonneg.mpr (hf t))
  apply sub_nonneg.mp
  apply ge_of_tendsto' (B.finish.sub A.finish)
  intro t
  have h := B.start.sub A.start
  rw [sub_zero] at h
  exact le_of_tendsto h ((eventually_le_atBot t).mono fun _ h' => hm h')

include A in
theorem nonneg (hf : ∀ t, 0 ≤ f t) : 0 ≤ m := by
  have hm := monotone_of_hasDerivAt_nonneg A.derivative hf
  exact ge_of_tendsto' A.finish (fun t =>
    le_of_tendsto A.start ((eventually_le_atBot t).mono fun _ h => hm h))

def sum {J : Type*} [Fintype J] {r : J → ℝ} {s : J → ℝ → ℝ}
    (P : ∀ j, Primitive (s j) (r j)) :
    Primitive (fun t => ∑ j, s j t) (∑ j, r j) where
  F := fun t => ∑ j, (P j).F t
  derivative := fun t => HasDerivAt.fun_sum (u := univ) (fun j _ => (P j).derivative t)
  start := by simpa using tendsto_finset_sum univ (fun j _ => (P j).start)
  finish := tendsto_finset_sum univ (fun j _ => (P j).finish)

theorem dominated {H : ℝ} (P : Profile H) (u : Curve) (hn : ∀ t, 0 ≤ u t)
    (hu : ∀ t, u t ≤ P.f t) : ∃ m, Nonempty (Primitive u m) := by
  let V (t : ℝ) := area 0 t u
  have hd (t : ℝ) : HasDerivAt V (u t) t := area_deriv u 0 t
  have hm := monotone_of_hasDerivAt_nonneg hd hn
  have hs : Monotone (fun t => P.F t - V t) :=
    monotone_of_hasDerivAt_nonneg (fun t => (P.df t).fun_sub (hd t))
      (fun t => sub_nonneg.mpr (hu t))
  have hp := P.terminal
  have hb : BddAbove (Set.range V) := by
    refine ⟨V 0 + H,?_⟩
    rintro _ ⟨t,rfl⟩
    rcases le_total 0 t with ht|ht
    · have h : P.F 0 - V 0 ≤ P.F t - V t := hs ht
      linarith only [h,P.F_le t,P.F_nonneg 0]
    exact (hm ht).trans (le_add_of_nonneg_right hp)
  have ha : BddBelow (Set.range V) := by
    refine ⟨V 0 - H,?_⟩
    rintro _ ⟨t,rfl⟩
    rcases le_total 0 t with ht|ht
    · exact (sub_le_self _ hp).trans (hm ht)
    have h : P.F t - V t ≤ P.F 0 - V 0 := hs ht
    linarith only [h,P.F_le 0,P.F_nonneg t]
  let l := ⨅ t, V t
  exact ⟨(⨆ t, V t) - l,⟨⟨fun t => V t - l,fun t => (hd t).sub_const l,
    by simpa only [l,sub_self] using (tendsto_atBot_ciInf hm ha).sub_const l,
    (tendsto_atTop_ciSup hm hb).sub_const l⟩⟩⟩

end Primitive
end EntropyIncrements
