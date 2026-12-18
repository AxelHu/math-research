import PeakFlat.CompletedTraceGauge
import PeakFlat.RenewalWordSummability

/-! Cohomological gauge identities for the renewal recurrence. Passing
to a limiting gauge removes the edge phases up to their actual
geometric error. The simultaneous limits are supplied explicitly. -/
noncomputable section
namespace PeakFlat.RenewalGaugeCocycle
open Finset Filter Topology
open PeakFlat.RenewalWordSummability
variable {I K : Type*}

theorem gauge_edge_of_limits
    (a v w : ℕ→ℂ) (a₀ v₀ w₀ : ℂ)
    (ha : Tendsto a atTop (𝓝 a₀)) (hv : Tendsto v atTop (𝓝 v₀)) (hw : Tendsto w atTop (𝓝 w₀))
    (hdev : Tendsto (fun n => a n*w n-v n) atTop (𝓝 0)) :
    v₀=a₀*w₀ := by
  have H : a₀*w₀-v₀=0 := tendsto_nhds_unique ((ha.mul hw).sub hv) hdev
  exact (sub_eq_zero.mp H).symm

theorem gauge_word_identity (d : I→ℕ) (R : I→Equiv.Perm K) (a : ℤ→K→I→ℂ) (u : ℤ→K→ℂ)
    (hu : ∀ n k i,u n k=a n k i*u (n-d i) (R i k))
    (w : List I) (n : ℤ) (k : K) :
    u n k=wordPhase d R a w n k*u (n-wordDuration d w) (wordState R w k) := by
  induction w generalizing n k with
  | nil => simp [wordPhase,wordDuration,wordState]
  | cons i w ih =>
      simpa only [wordPhase,wordDuration,wordState,Nat.cast_add,←sub_sub,mul_assoc]
        using (hu n k i).trans (congrArg (a n k i*·) (ih (n-d i) (R i k)))

theorem gauge_period_from_neutral_word (d : I→ℕ) (R : I→Equiv.Perm K)
    (a : ℤ→K→I→ℂ) (u : ℤ→K→ℂ)
    (hu : ∀ n k i,u n k=a n k i*u (n-d i) (R i k))
    (w : List I) (hState : ∀ k,wordState R w k=k)
    (hPhase : ∀ n k,wordPhase d R a w n k=1) :
    ∀ k, Function.Periodic (u · k) (wordDuration d w : ℤ) := by
  intro k n
  simpa only [hPhase,hState,one_mul,add_sub_cancel_right] using
    gauge_word_identity d R a u hu w (n+wordDuration d w) k

theorem gauged_renewal_error [Fintype I] (p : I→ℝ) (d : I→ℕ) (R : I→Equiv.Perm K)
    (z u : ℤ→K→ℂ) (a b : ℤ→K→I→ℂ) (hp : ∀ i,0≤p i) (hMass : ∑ i,p i=1)
    (hz : ∀ n k,‖z n k‖≤1) (hu : ∀ n k,‖u n k‖=1)
    (hg : ∀ n k i,u n k=b n k i*u (n-d i) (R i k))
    (hRec : ∀ n k,z n k=∑ i,(p i:ℂ)*(a n k i*z (n-d i) (R i k)))
    (n : ℤ) (k : K) (ε : ℝ) (hError : ∀ i,‖a n k i-b n k i‖≤ε) :
    ‖z n k/u n k-∑ i,(p i:ℂ)*(z (n-d i) (R i k)/u (n-d i) (R i k))‖≤ε := by
  have hu₀ (m : ℤ) (s : K) : u m s≠0 := by
    intro he
    simpa only [he,norm_zero,zero_ne_one] using hu m s
  have he :
      z n k/u n k-∑ i,(p i:ℂ)*(z (n-d i) (R i k)/u (n-d i) (R i k)) =
      ∑ i,(p i:ℂ)*((a n k i-b n k i)*z (n-d i) (R i k)/u n k) := by
    rw [hRec,div_eq_mul_inv,Finset.sum_mul,←sum_sub_distrib]
    refine sum_congr rfl (fun i _=>?_)
    have H : b n k i*z (n-d i) (R i k)/u n k =
        z (n-d i) (R i k)/u (n-d i) (R i k) := by
      have HE := hg n k i
      field_simp [hu₀]
      linear_combination -z (n-d i) (R i k)*HE
    rw [sub_mul,sub_div,H,div_eq_mul_inv]
    ring
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i,p i*ε := by
      refine sum_le_sum (fun i _=>?_ )
      rw [norm_mul,norm_div,norm_mul,hu,div_one,Complex.norm_real,Real.norm_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (norm_nonneg _) (hz _ _)).trans
        (hError i)) (hp i)
    _ = ε := by rw [←sum_mul,hMass,one_mul]

#print axioms gauge_edge_of_limits
#print axioms gauge_period_from_neutral_word
#print axioms gauged_renewal_error
end PeakFlat.RenewalGaugeCocycle
