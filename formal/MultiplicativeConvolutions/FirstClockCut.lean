import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Exact deterministic first cuts for positive finite-letter clock
durations: bounded read length, bounded overshoot, finite-prefix
dependence, and guaranteed fresh letters at the next coarse stop.
These are pointwise facts, with no probabilistic assumptions. -/
noncomputable section
namespace MultiplicativeConvolutions.FirstClockCut
open Finset

def elapsed {A : Type*} (duration : A→ℝ) (x : ℕ→A) (n : ℕ) : ℝ :=
  ∑ i∈Finset.range n,duration (x i)

theorem elapsed_succ {A : Type*} (duration : A→ℝ) (x : ℕ→A) (n : ℕ) :
    elapsed duration x (n+1)=elapsed duration x n+duration (x n) := by
  simp only [elapsed,Finset.sum_range_succ]

theorem elapsed_mono {A : Type*} (duration : A→ℝ) (x : ℕ→A)
    (h : ∀ a,0≤duration a) : Monotone (elapsed duration x) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [elapsed_succ]
  linarith only [h (x n)]

theorem elapsed_lower {A : Type*} (duration : A→ℝ) {a : ℝ}
    (ha : ∀ x,a≤duration x) (x : ℕ→A) (n : ℕ) :
    (n:ℝ)*a≤elapsed duration x n := by
  calc
    _ = ∑ _∈Finset.range n,a := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _=>ha (x i)

theorem elapsed_upper_extra {A : Type*} (duration : A→ℝ) {b : ℝ}
    (hb : ∀ x,duration x≤b) (x : ℕ→A) (n k : ℕ) :
    elapsed duration x (n+k)≤elapsed duration x n+(k:ℝ)*b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ,elapsed_succ,Nat.cast_succ]
    linarith only [ih,hb (x (n+k))]

theorem elapsed_agree {A : Type*} (duration : A→ℝ) {x y : ℕ→A} {n : ℕ}
    (h : ∀ i<n,x i=y i) :
    elapsed duration x n=elapsed duration y n :=
  Finset.sum_congr rfl fun i hi=>congrArg duration (h i (Finset.mem_range.mp hi))

theorem exists_cut {A : Type*} (duration : A→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ x,a≤duration x)
    (x : ℕ→A) (t : ℝ) : ∃ n,t≤elapsed duration x n := by
  obtain ⟨n,hn⟩ := exists_nat_gt (t/a)
  exact ⟨n,((div_lt_iff₀ ha).mp hn).le.trans (elapsed_lower duration hA x n)⟩

def firstCut {A : Type*} (duration : A→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ x,a≤duration x)
    (x : ℕ→A) (t : ℝ) : ℕ :=
  Nat.find (exists_cut duration ha hA x t)

theorem firstCut_reaches {A : Type*} (duration : A→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ x,a≤duration x)
    (x : ℕ→A) (t : ℝ) :
    t≤elapsed duration x (firstCut duration ha hA x t) :=
  Nat.find_spec (exists_cut duration ha hA x t)

theorem firstCut_earlier {A : Type*} (duration : A→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ x,a≤duration x)
    (x : ℕ→A) (t : ℝ) {k : ℕ} (hk : k<firstCut duration ha hA x t) :
    elapsed duration x k<t :=
  lt_of_not_ge (Nat.find_min (exists_cut duration ha hA x t) hk)

theorem firstCut_bound {A : Type*} (duration : A→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ x,a≤duration x)
    (x : ℕ→A) (t : ℝ) (K : ℕ) (hK : t≤(K:ℝ)*a) :
    firstCut duration ha hA x t≤K :=
  Nat.find_min' (exists_cut duration ha hA x t) (hK.trans (elapsed_lower duration hA x K))

theorem firstCut_prefix_invariant {A : Type*} (duration : A→ℝ) {a : ℝ}
    (ha : 0<a) (hA : ∀ x,a≤duration x) {x y : ℕ→A} (t : ℝ)
    (h : ∀ i<firstCut duration ha hA x t,x i=y i) :
    firstCut duration ha hA y t=firstCut duration ha hA x t := by
  let nx := firstCut duration ha hA x t
  let ny := firstCut duration ha hA y t
  change ny=nx
  have hN := firstCut_reaches duration ha hA x t
  rw [elapsed_agree duration h] at hN
  apply le_antisymm (Nat.find_min' (exists_cut duration ha hA y t) hN)
  by_contra! H
  have hy := firstCut_reaches duration ha hA y t
  have hx := firstCut_earlier duration ha hA x t H
  rw [elapsed_agree duration (fun i hi=>h i (hi.trans H))] at hx
  exact (not_lt_of_ge hy) hx

theorem clock_overshoot {A : Type*} (duration : A→ℝ) {a b : ℝ}
    (ha : 0<a) (hA : ∀ x,a≤duration x) (hb : 0<b) (hB : ∀ x,duration x≤b)
    (x : ℕ→A) {t : ℝ} (ht : 0≤t) :
    elapsed duration x (firstCut duration ha hA x t)<t+b := by
  let n := firstCut duration ha hA x t
  change elapsed duration x n<t+b
  by_cases hn : n=0
  · simp [hn,elapsed,add_pos_of_nonneg_of_pos ht hb]
  · have hN : n-1+1=n := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hn)
    have hPrev := firstCut_earlier duration ha hA x t (Nat.pred_lt hn)
    change elapsed duration x (n-1)<t at hPrev
    have H := elapsed_succ duration x (n-1)
    rw [hN] at H
    linarith only [H,hPrev,hB (x (n-1))]

theorem fresh_letters_by_next_cut {A : Type*} (duration : A→ℝ) {a b : ℝ}
    (ha : 0<a) (hA : ∀ x,a≤duration x) (hb : 0<b) (hB : ∀ x,duration x≤b)
    (x : ℕ→A) {t T : ℝ} (ht : 0≤t) (K : ℕ) (hT : t+b+(K:ℝ)*b≤T) :
    firstCut duration ha hA x t+K<firstCut duration ha hA x T := by
  by_contra! h
  have hM := elapsed_mono duration x (fun s=>(ha.trans_le (hA s)).le) h
  have hU := elapsed_upper_extra duration hB x (firstCut duration ha hA x t) K
  have hO := clock_overshoot duration ha hA hb hB x ht
  have hR := firstCut_reaches duration ha hA x T
  linarith


end MultiplicativeConvolutions.FirstClockCut
