import ConditionalPowers.ClockComposition
import Mathlib.Tactic

/-! For positive durations the last-letter overshoot interval is
exactly the set of times that read the given prefix. Strict target
overshoots are stable under perturbing starting delays, clock time,
or the duration assigned to the prescribed word. -/
noncomputable section
namespace ConditionalPowers.LongestLetterStop
open Finset Set OrdinaryStop ClockComposition

theorem elapsed_mono {A : Type*} (d : A→ℝ) (hd : ∀ a,0≤d a) (z : ℕ→A) :
    Monotone (elapsed d z) := by
  intro i j hij
  unfold elapsed
  exact sum_le_sum_of_subset_of_nonneg (range_mono hij) (fun k _ _=>hd (z k))

theorem elapsed_succ {A : Type*} (d : A→ℝ) (z : ℕ→A) (n : ℕ) :
    elapsed d z (n+1)=elapsed d z n+d (z n) := by
  simp only [elapsed,sum_range_succ]

theorem cut_succ_iff_residual {A : Type*} (d : A→ℝ) (hd : ∀ a,0≤d a)
    (z : ℕ→A) (delay time : ℝ) (N : ℕ)
    (hN : ∀ w,time-delay≤elapsed d w N) (n : ℕ) :
    cutIndex d (time-delay) N hN z=n+1 ↔
    0≤delay+elapsed d z (n+1)-time ∧ delay+elapsed d z (n+1)-time<d (z n) := by
  constructor
  · intro h
    have H := cutIndex_hits d (time-delay) N hN z
    rw [h] at H
    have H' := cut_before_not_hit d (time-delay) N hN z (i:=n) (by rw [h]; omega)
    have hh := lt_of_not_ge H'
    exact ⟨by linarith only [H],by rw [elapsed_succ]; linarith only [hh]⟩
  · rintro ⟨hlo,hhi⟩
    apply cut_eq_of_first
    · linarith only [hlo]
    · intro j hj hh
      have Hj := elapsed_mono d hd z (show j≤n by omega)
      rw [elapsed_succ] at hhi
      linarith only [hhi,Hj,hh]

/-- The interior target condition makes one prescribed final letter
an actual stopping letter, with the selected amount of tolerance. -/
theorem stable_last_letter {A : Type*} (d : A→ℝ) (hd : ∀ a,0≤d a)
    (z : ℕ→A) (delay time : ℝ) (N : ℕ)
    (hN : ∀ w,time-delay≤elapsed d w N) (n : ℕ) {r e : ℝ}
    (hr : e≤r ∧ r+e≤d (z n))
    (he : |delay+elapsed d z (n+1)-time-r|<e) :
    cutIndex d (time-delay) N hN z=n+1 := by
  rw [cut_succ_iff_residual _ hd]
  have H := abs_lt.mp he
  exact ⟨by linarith only [hr.1,H.1],by linarith only [hr.2,H.2]⟩

theorem stable_joint_last_letters {I : Type*} {A : I→Type*}
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0≤d i a)
    (z : ∀ i,ℕ→A i) (delay : I→ℝ) (time : ℝ) (N n : I→ℕ)
    (hN : ∀ i (w : ℕ→A i),time-delay i≤elapsed (d i) w (N i))
    (r e : I→ℝ)
    (hr : ∀ i,e i≤r i ∧ r i+e i≤d i (z i (n i)))
    (he : ∀ i,|delay i+elapsed (d i) (z i) (n i+1)-time-r i|<e i) :
    ∀ i,cutIndex (d i) (time-delay i) (N i) (hN i) (z i)=n i+1 :=
  fun i=>stable_last_letter (d i) (hd i) (z i) (delay i) time (N i) (hN i) (n i) (hr i) (he i)

#print axioms cut_succ_iff_residual
#print axioms stable_last_letter
#print axioms stable_joint_last_letters
end ConditionalPowers.LongestLetterStop
