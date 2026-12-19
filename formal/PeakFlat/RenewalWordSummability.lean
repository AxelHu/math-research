import PeakFlat.Renewal
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! The genuine renewal deviations are square summable along any fixed
finite word, including its time lags. Equal endpoint words can therefore
be compared without losing the square-summability needed for Pisot. -/
noncomputable section
namespace PeakFlat.RenewalWordSummability
open Finset Filter Topology

variable {I K : Type*} [Fintype I] [Fintype K]


theorem renewal_edge_summable (p : I→ℝ) (d : I→ℕ) (R : I→Equiv.Perm K)
    (z : ℤ→K→ℂ) (a : ℤ→K→I→ℂ)
    (hp : ∑ i,p i=1) (hP : ∀ i,0<p i)
    (hz : ∀ n k,‖z n k‖≤1) (ha : ∀ n k i,‖a n k i‖=1)
    (hr : ∀ n k,∑ i,(p i:ℂ)*(a n k i*z (n-d i) (R i k))=z n k)
    (k : K) (i : I) : Summable (fun n : ℕ=>‖a n k i*z ((n:ℤ)-d i) (R i k)-z n k‖^2) := by
  classical
  let E (n : ℕ) (h : K) (j : I) := ‖a n h j*z ((n:ℤ)-d j) (R j h)-z n h‖^2
  apply summable_of_sum_range_le (c:=(∑ j,p j*((d j:ℝ)*(Fintype.card K:ℝ)))/p i)
    (fun _=>sq_nonneg _) fun N=>?_
  apply (le_div_iff₀ (hP i)).mpr
  rw [mul_comm _ (p i),Finset.mul_sum]
  have H := PeakFlat.renewal p d R z a hp (fun j=>(hP j).le) hz ha hr N
  refine (Finset.sum_le_sum (fun n _=>?_)).trans H
  have hterm (l : K) (j : I) : 0≤p j*E n l j := mul_nonneg (hP j).le (sq_nonneg _)
  have h₁ : p i*E n k i≤∑ j,p j*E n k j :=
    Finset.single_le_sum (fun j _=>hterm k j) (mem_univ i)
  have h₂ : ∑ j,p j*E n k j≤∑ h : K,∑ j,p j*E n h j :=
    Finset.single_le_sum (fun h _=>sum_nonneg fun j _=>hterm h j) (mem_univ k)
  exact h₁.trans h₂

omit [Fintype I] [Fintype K] in
def wordState (R : I→Equiv.Perm K) : List I→K→K
  | [],k=>k
  | i::is,k=>wordState R is (R i k)

omit [Fintype I] [Fintype K] in
def wordDuration (d : I→ℕ) : List I→ℕ
  | []=>0
  | i::is=>d i+wordDuration d is

omit [Fintype I] [Fintype K] in
def wordPhase (d : I→ℕ) (R : I→Equiv.Perm K) (a : ℤ→K→I→ℂ) : List I→ℤ→K→ℂ
  | [],_,_=>1
  | i::is,n,k=>a n k i * wordPhase d R a is (n-d i) (R i k)

omit [Fintype I] [Fintype K] in
theorem summable_shift_int (f : ℤ→ℝ) (s : ℕ) (hf : Summable (fun n : ℕ=>f n)) :
    Summable (fun n : ℕ=>f ((n:ℤ)-s)) := by
  apply (summable_nat_add_iff s).mp
  simpa only [Nat.cast_add,add_sub_cancel_right] using hf

omit [Fintype I] [Fintype K] in
theorem word_deviation_sq_summable (d : I→ℕ) (R : I→Equiv.Perm K)
    (z : ℤ→K→ℂ) (a : ℤ→K→I→ℂ)
    (ha : ∀ n k i,‖a n k i‖=1)
    (hEdge : ∀ k i,Summable (fun n : ℕ=>‖a n k i*z ((n:ℤ)-d i) (R i k)-z n k‖^2)) :
    ∀ (w : List I) k,
      Summable (fun n : ℕ=>‖wordPhase d R a w n k *
        z ((n:ℤ)-wordDuration d w) (wordState R w k)-z n k‖^2) := by
  intro w
  induction w with
  | nil => intro k; simp [wordPhase,wordDuration,wordState]
  | cons i w ih =>
    intro k
    let F (n : ℤ) := ‖wordPhase d R a w n (R i k) *
      z (n-wordDuration d w) (wordState R w (R i k))-z n (R i k)‖^2
    have hTail : Summable (fun n : ℕ=>F ((n:ℤ)-d i)) := summable_shift_int F (d i) (ih (R i k))
    have hBig := (hTail.mul_left 2).add ((hEdge k i).mul_left 2)
    apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) ?_ hBig
    intro n
    let y := wordPhase d R a w ((n:ℤ)-d i) (R i k) *
      z (((n:ℤ)-d i)-wordDuration d w) (wordState R w (R i k))
    let x := z ((n:ℤ)-d i) (R i k)
    have he (u : ℂ) : ‖a n k i*u‖=‖u‖ := by rw [norm_mul,ha,one_mul]
    simp only [wordPhase,wordDuration,wordState,Nat.cast_add,←sub_sub,mul_assoc]
    change ‖a n k i*y-z n k‖^2≤2*‖y-x‖^2+2*‖a n k i*x-z n k‖^2
    rw [show a n k i*y-z n k=a n k i*(y-x)+(a n k i*x-z n k) by ring]
    have H := (norm_add_le (a n k i*(y-x)) (a n k i*x-z n k))
    rw [he] at H
    have H' := pow_le_pow_left₀ (norm_nonneg _) H 2
    nlinarith only [H',sq_nonneg (‖y-x‖-‖a n k i*x-z n k‖)]

omit [Fintype I] [Fintype K] in
theorem equal_endpoint_phase_sq_summable (d : I→ℕ) (R : I→Equiv.Perm K)
    (z : ℤ→K→ℂ) (a : ℤ→K→I→ℂ)
    (ha : ∀ n k i,‖a n k i‖=1)
    (hEdge : ∀ k i,Summable (fun n : ℕ=>‖a n k i*z ((n:ℤ)-d i) (R i k)-z n k‖^2))
    (u v : List I) (k : K) (hDuration : wordDuration d u=wordDuration d v)
    (hState : wordState R u k=wordState R v k) {c : ℝ} (hc : 0<c)
    (hRes : ∀ᶠ n : ℕ in atTop,
      c≤‖z ((n:ℤ)-wordDuration d u) (wordState R u k)‖) :
    Summable (fun n : ℕ=>‖wordPhase d R a u n k-wordPhase d R a v n k‖^2) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hRes
  apply (summable_nat_add_iff N).mp
  let w (n : ℕ) := z ((n:ℤ)-wordDuration d u) (wordState R u k)
  let Eu (n : ℕ) := ‖wordPhase d R a u n k*w n-z n k‖^2
  let Ev (n : ℕ) := ‖wordPhase d R a v n k*w n-z n k‖^2
  have hu : Summable Eu := word_deviation_sq_summable d R z a ha hEdge u k
  have hv : Summable Ev := by
    dsimp only [Ev,w]
    rw [hDuration,hState]
    exact word_deviation_sq_summable d R z a ha hEdge v k
  have hBig : Summable (fun n=>2/(c^2)*(Eu (n+N)+Ev (n+N))) :=
    (((summable_nat_add_iff N).mpr hu).add ((summable_nat_add_iff N).mpr hv)).mul_left _
  apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) ?_ hBig
  intro n
  let j := n+N
  let A := wordPhase d R a u j k*w j-z j k
  let B := wordPhase d R a v j k*w j-z j k
  let Δ := wordPhase d R a u j k-wordPhase d R a v j k
  have he : Δ*w j=A-B := by dsimp only [Δ,A,B]; ring
  have H := norm_sub_le A B
  rw [←he,norm_mul] at H
  have HH : ‖Δ‖*c≤‖A‖+‖B‖ :=
    (mul_le_mul_of_nonneg_left (hN _ (Nat.le_add_left _ _)) (norm_nonneg _)).trans H
  have Hsq := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hc.le) HH 2
  rw [mul_pow] at Hsq
  change ‖Δ‖^2≤2/(c^2)*(‖A‖^2+‖B‖^2)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [Hsq,sq_nonneg (‖A‖-‖B‖)]

#print axioms renewal_edge_summable
#print axioms word_deviation_sq_summable
#print axioms equal_endpoint_phase_sq_summable
end PeakFlat.RenewalWordSummability
