import PeakFlat.RenewalWordSummability
import PeakFlat.CompletedTraceGauge

/-! Two words differing by the placement of a neutral return produce
exactly the phase lag used in the Pisot step. -/
noncomputable section
namespace PeakFlat.NeutralWordPhaseLag
open Filter Topology PeakFlat.RenewalWordSummability PeakFlat.CompletedTraceGauge
  PeakFlat.PhaseIntegerDistance
variable {I K : Type*}

theorem wordDuration_append (d : I→ℕ) (u v : List I) :
    wordDuration d (u++v)=wordDuration d u+wordDuration d v := by
  induction u with
  | nil => simp [wordDuration]
  | cons i u ih => simp [wordDuration,ih,add_assoc]

theorem wordState_append (R : I→Equiv.Perm K) (u v : List I) (k : K) :
    wordState R (u++v) k=wordState R v (wordState R u k) := by
  induction u generalizing k with
  | nil => rfl
  | cons i u ih => exact ih (R i k)

theorem wordPhase_append (d : I→ℕ) (R : I→Equiv.Perm K) (a : ℤ→K→I→ℂ)
    (u v : List I) (n : ℤ) (k : K) :
    wordPhase d R a (u++v) n k =
      wordPhase d R a u n k * wordPhase d R a v (n-wordDuration d u) (wordState R u k) := by
  induction u generalizing n k with
  | nil => simp [wordPhase,wordDuration,wordState]
  | cons i u ih =>
      simp only [List.cons_append,wordPhase,wordState,wordDuration,Nat.cast_add,←sub_sub,mul_assoc,ih]

theorem neutral_return_phase_lag (d : I→ℕ) (R : I→Equiv.Perm K)
    (z : ℤ→K→ℂ) (a : ℤ→K→I→ℂ) (f : ℤ→ℝ) (i : I) (k : K) (w : List I)
    (ha : ∀ n k i,‖a n k i‖=1)
    (hEdge : ∀ k i,Summable (fun n : ℕ=>‖a n k i*z ((n:ℤ)-d i) (R i k)-z n k‖^2))
    (hState : ∀ k,wordState R w k=k) (hPhase : ∀ n k,wordPhase d R a w n k=1)
    (hF : ∀ n,a n k i=phase (f n)) {c : ℝ} (hc : 0<c)
    (hRes : ∀ᶠ n : ℕ in atTop,
      c≤‖z ((n:ℤ)-wordDuration d ([i]++w)) (R i k)‖) :
    Summable (fun n : ℕ=>‖phase (f ((n:ℤ)+(wordDuration d w:ℤ))-f n)-1‖^2) := by
  have hd : wordDuration d ([i]++w)=wordDuration d (w++[i]) := by
    simp only [wordDuration_append,wordDuration,Nat.add_zero,add_comm]
  have hs : wordState R ([i]++w) k=wordState R (w++[i]) k := by
    simp only [wordState_append,hState,wordState]
  have hSQ := equal_endpoint_phase_sq_summable d R z a ha hEdge ([i]++w) (w++[i]) k hd hs hc
    (by simpa only [wordState_append,hState,wordState] using hRes)
  have hP (n : ℕ) :
      wordPhase d R a ([i]++w) n k-wordPhase d R a (w++[i]) n k =
        phase (f n)-phase (f ((n:ℤ)-wordDuration d w)) := by
    simp only [wordPhase_append,hPhase,hState,wordPhase,mul_one,one_mul,hF]
  have hShift := (summable_nat_add_iff (wordDuration d w)).mpr hSQ
  convert hShift using 1
  funext n
  rw [hP,Nat.cast_add,add_sub_cancel_right]
  have H := phase_dist_eq (f ((n:ℤ)+(wordDuration d w:ℤ))) (f n)
  rw [dist_eq_norm] at H
  exact congrArg (·^2) H.symm

#print axioms neutral_return_phase_lag
end PeakFlat.NeutralWordPhaseLag
