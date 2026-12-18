import MultiplicativeConvolutions.ActualClockRescaling

/-! Successive clock cuts and one combined cut read exactly the same
signed original word. This holds pointwise, also on clock boundaries. -/
noncomputable section
namespace MultiplicativeConvolutions.RenewalCutSemigroup
open Finset
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling

theorem elapsed_add {A : Type*} (d : A→ℝ) (x : ℕ→A) (n k : ℕ) :
    elapsed d x (n+k)=elapsed d x n+elapsed d (fun i=>x (n+i)) k := by
  induction k with
  | zero => simp [elapsed]
  | succ k ih =>
    rw [Nat.add_succ,elapsed_succ,elapsed_succ,ih]
    ring

theorem cut_mono {A : Type*} (d : A→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ x,a≤d x)
    (x : ℕ→A) : Monotone (firstCut d ha hA x) := by
  intro t T h
  exact Nat.find_min' (exists_cut d ha hA x t) (h.trans (firstCut_reaches d ha hA x T))

theorem firstCut_add {A : Type*} (d : A→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ x,a≤d x)
    (x : ℕ→A) {t T : ℝ} (ht : t≤T) :
    let n := firstCut d ha hA x t
    firstCut d ha hA x T =
      n+firstCut d ha hA (fun i=>x (n+i)) (T-elapsed d x n) := by
  let n := firstCut d ha hA x t
  let m := firstCut d ha hA x T
  let k := firstCut d ha hA (fun i=>x (n+i)) (T-elapsed d x n)
  change m=n+k
  have hnm : n≤m := cut_mono d ha hA x ht
  have hm : T≤elapsed d x m := firstCut_reaches d ha hA x T
  have hk : T-elapsed d x n≤elapsed d (fun i=>x (n+i)) k :=
    firstCut_reaches d ha hA _ _
  have hnk : T≤elapsed d x (n+k) := by
    rw [elapsed_add]
    linarith
  apply le_antisymm (Nat.find_min' (exists_cut d ha hA x T) hnk)
  have hsum : n+(m-n)=m := by omega
  have hmn : T-elapsed d x n≤elapsed d (fun i=>x (n+i)) (m-n) := by
    rw [←hsum,elapsed_add] at hm
    linarith
  have hkm : k≤m-n := Nat.find_min' (exists_cut d ha hA _ _) hmn
  simpa only [hsum] using (Nat.add_le_add_left hkm n)

theorem prefixSlope_add {m : ℕ} (s : Fin m→ℝ) (x : ℕ→Fin m) (n k : ℕ) :
    prefixSlope s x (n+k)=prefixSlope s x n*prefixSlope s (fun i=>x (n+i)) k := by
  induction k with
  | zero => simp [prefixSlope]
  | succ k ih =>
    rw [Nat.add_succ]
    change (∏ j∈Finset.range (n+k+1),s (x j)) =
      prefixSlope s x n*(∏ j∈Finset.range (k+1),s (x (n+j)))
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    change prefixSlope s x (n+k)*s (x (n+k))=
      prefixSlope s x n*(prefixSlope s (fun i=>x (n+i)) k*s (x (n+k)))
    rw [ih,mul_assoc]

theorem advance_overshoot {A : Type*} (d : A→ℝ) {a B : ℝ}
    (ha : 0<a) (hA : ∀ x,a≤d x) (hB : ∀ x,d x≤B)
    (x : ℕ→A) {c t : ℝ} (hc : c≤B) (ht : 0≤t) :
    let n := firstCut d ha hA x (t-c)
    0≤c+elapsed d x n-t ∧ c+elapsed d x n-t≤B := by
  let n := firstCut d ha hA x (t-c)
  change 0≤c+elapsed d x n-t ∧ c+elapsed d x n-t≤B
  have hn := firstCut_reaches d ha hA x (t-c)
  constructor
  · linarith
  · by_cases hn0 : n=0
    · rw [hn0]
      simp only [elapsed,Finset.range_zero,Finset.sum_empty,add_zero]
      linarith
    · have hn1 : n-1+1=n := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hn0)
      have hprev := firstCut_earlier d ha hA x (t-c) (Nat.pred_lt hn0)
      change elapsed d x (n-1)<t-c at hprev
      have hs := elapsed_succ d x (n-1)
      rw [hn1] at hs
      linarith only [hprev,hs,hB (x (n-1))]

theorem actual_signed_state_semigroup {m : ℕ} (s : Fin m→ℝ)
    {a : ℝ} (ha : 0<a) (hA : ∀ j,a≤clockDuration s j)
    (x : ℕ→Fin m) (z c t : ℝ) {b : ℝ} (hb : 0≤b) :
    let n := firstCut (clockDuration s) ha hA x (t-c)
    let n' := firstCut (clockDuration s) ha hA (fun i=>x (n+i))
      (b-(c+elapsed (clockDuration s) x n-t))
    let N := firstCut (clockDuration s) ha hA x (t+b-c)
    N=n+n' ∧
      Real.exp (t+b)*z*prefixSlope s x N =
        Real.exp b*(Real.exp t*z*prefixSlope s x n)*prefixSlope s (fun i=>x (n+i)) n' := by
  intro n n' N
  have hT : t-c≤t+b-c := by linarith
  have hN : N=n+n' := by
    have H := firstCut_add (clockDuration s) ha hA x hT
    dsimp at H
    refine H.trans ?_
    congr 2
    dsimp [n]
    ring
  refine ⟨hN,?_⟩
  rw [hN,prefixSlope_add,Real.exp_add]
  ring

end MultiplicativeConvolutions.RenewalCutSemigroup
