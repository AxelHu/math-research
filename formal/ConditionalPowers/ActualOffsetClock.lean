import ConditionalPowers.TrueStopHorizon
import ConditionalPowers.TransferStops
import ConditionalPowers.PhysicalSimilarityCriterion
import Mathlib.Tactic
noncomputable section
open Set Real Finset
open scoped Classical
namespace ConditionalPowers.ActualOffsetClock
open TransferStops OrdinaryStop TrueStopHorizon

def blockTime (J:ℝ) (r h:ℕ):ℕ→ℝ
  | 0=>time J r
  | n+1=>blockTime J r h n+(h:ℝ)*J

theorem block_eq (J:ℝ) (r h n:ℕ):blockTime J r h n=time J (r+n*h):=by
  induction n with
  | zero=>simp [blockTime]
  | succ n ih=>rw [blockTime,ih,time_eq,time_eq];push_cast;ring

theorem le_log {J M:ℝ} (hJ:0<J) (hM:1≤M) {r h:ℕ} (hh:0<h) (hr:r≤⌊log M/J⌋₊)
    (n:ℕ) (hn:n≤(⌊log M/J⌋₊-r)/h):blockTime J r h n≤log M:=by
  let N:=⌊log M/J⌋₊
  have hi:n*h≤N-r:=(Nat.le_div_iff_mul_le hh).mp hn
  have h':r+n*h≤N:=by change r≤N at hr;omega
  have hN:(N:ℝ)≤log M/J:=Nat.floor_le (div_nonneg (log_nonneg hM) hJ.le)
  rw [block_eq,time_eq];exact (le_div_iff₀ hJ).mp ((show ((r+n*h:ℕ):ℝ)≤N by exact_mod_cast h').trans hN)

variable {I:Type*} {A:I→Type*}
theorem factors {bmin J M:ℝ} (hmin:0<bmin) (d:∀ i,A i→ℝ) (hd:∀ i a,bmin≤d i a)
    (pad:∀ i,A i) (hJ:0<J) (hM:1≤M) {r h:ℕ} (hh:0<h) (hr:r≤⌊log M/J⌋₊)
    (Nt:I→ℕ) (ht:∀ i x,log M≤elapsed (d i) x (Nt i)):
    let a:=blockTime J r h
    let D:=fun n (_:I)=>⌈a n/bmin⌉₊
    let W:=fun n=>read d (fun _=>a n) (D n) (PhysicalSimilarityCriterion.horizon hmin d hd (a n)) pad
    let Tm:=read d (fun _=>log M) Nt ht pad
    let L:=(⌊log M/J⌋₊-r)/h
    ∃ par:∀ n,Words A (D (n+1))→Words A (D n), ∃ F:∀ n,Words A Nt→Words A (D n),
      (∀ n x,par n (W (n+1) x)=W n x) ∧ (∀ n≤L,∀ x,F n (Tm x)=W n x) := by
  classical
  intro a D W Tm L
  have st n:a n≤a (n+1):=by change a n≤a n+(h:ℝ)*J;exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hJ.le)
  have hp n:=TransferStops.factors d (fun _=>a n) (fun _=>a (n+1)) (fun _=>st n)
    (D n) (D (n+1)) (PhysicalSimilarityCriterion.horizon hmin d hd _) (PhysicalSimilarityCriterion.horizon hmin d hd _) pad
  have hf n (hn:n≤L):=TransferStops.factors d (fun _=>a n) (fun _=>log M)
    (fun _=>le_log hJ hM hh hr n hn) (D n) Nt (PhysicalSimilarityCriterion.horizon hmin d hd _) ht pad
  let f:=fun n (w:Words A Nt)=>if hn:n≤L then (hf n hn).choose w else W n (complete Nt pad w)
  exact ⟨fun n=>(hp n).choose,f,fun n=>(hp n).choose_spec,fun n hn x=>by simpa only [f,dif_pos hn] using (hf n hn).choose_spec x⟩
#print axioms le_log
#print axioms factors
end ConditionalPowers.ActualOffsetClock
