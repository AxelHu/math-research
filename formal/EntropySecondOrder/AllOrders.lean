import EntropySecondOrder.Identical
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Strict normalized growth and the relative increment at all orders
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

theorem log_gain {a b r : ℝ} (hr : 0 < r) (hab : a ≤ b)
    (h : (1+r)*exp (2*a) < exp (2*b) + 64*r) :
    log (1+r)/2 * (1-64*exp (-(2*a))) < b-a := by
  let u := 64*exp (-(2*a))
  have hu : 0 < u := mul_pos (by norm_num) (exp_pos _)
  have hp := log_pos (show 1 < 1+r by linarith)
  change log (1+r)/2 * (1-u) < _
  rcases lt_or_ge 1 u with ht|ht
  · exact (mul_neg_of_pos_of_neg (half_pos hp) (sub_neg.mpr ht)).trans_le (sub_nonneg.mpr hab)
  have hc := convexOn_exp.2 (Set.mem_univ (log (1+r))) (Set.mem_univ (0:ℝ))
    (sub_nonneg.mpr ht) hu.le (sub_add_cancel _ _)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
    exp_zero,exp_log (by linarith : 0 < 1+r)] at hc
  have he : exp ((1-u)*log (1+r)) < exp (2*b-2*a) := by
    rw [exp_sub,lt_div_iff₀ (exp_pos _)]
    refine (mul_le_mul_of_nonneg_right hc (exp_pos (2*a)).le).trans_lt ?_
    have hz : u * exp (2*a) = 64 := by
      unfold u
      rw [exp_neg]
      field_simp
    linarith only [h,congrArg (fun v : ℝ => v*r) hz]
  linarith only [exp_lt_exp.mp he]

variable {Ω G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (w : Ω → ℝ) (X : Ω → G) (hw : ∀ i, 0 < w i)
    (hs : HasSum w 1) (he : Summable (fun x => w x * (-log (w x))))
include hw hs he

theorem iid_power_step {n : ℕ} (hn : 0 < n) :
    (exp (2*iidEntropy w X n) - 64)/(n:ℝ) <
      (exp (2*iidEntropy w X (n+1)) - 64)/((n+1 : ℕ) : ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h := (deletion_step w X hw hs he hn).2
  rw [div_lt_div_iff₀ hn' (by positivity)]
  push_cast
  field_simp at h
  linarith only [h]

theorem iid_power_strictMono :
    StrictMonoOn (fun n => (exp (2*iidEntropy w X n) - 64)/(n:ℝ)) (Set.Ici 1) := by
  intro a ha b _ hab
  have h : ∀ m, a < m →
      (exp (2*iidEntropy w X a)-64)/(a:ℝ) < (exp (2*iidEntropy w X m)-64)/(m:ℝ) := by
    intro m ht
    induction m, ht using Nat.le_induction with
    | base => exact iid_power_step w X hw hs he ha
    | succ n hn ih => exact ih.trans (iid_power_step w X hw hs he (by omega))
  exact h b hab

theorem iid_increment {n : ℕ} (hn : 0 < n) :
    log (1+1/(n:ℝ))/2 * (1-64*exp (-(2*iidEntropy w X n))) <
      iidEntropy w X (n+1) - iidEntropy w X n := by
  obtain ⟨ha,hb⟩ := deletion_step w X hw hs he hn
  apply log_gain (by positivity) ha
  rw [mul_one_div]
  exact hb

theorem iid_uniform {ε : ℝ} (hε : 0 < ε)
    (ha : log 8 + log (1/ε)/2 ≤ countableEntropy w X) {n : ℕ} (hn : 0 < n) :
    log (1+1/(n:ℝ))/2 * (1-ε) < iidEntropy w X (n+1) - iidEntropy w X n := by
  have h := ha.trans (input_lower w X hw hs he hn)
  have hk : 2*log 8 + log (1/ε) ≤ 2*iidEntropy w X n := by linarith only [h]
  have hx := Real.exp_le_exp.mpr hk
  rw [exp_add,two_mul,exp_add,exp_log (by norm_num : (0:ℝ)<8),
    exp_log (by positivity : 0 < 1/ε)] at hx
  have hu : 64*exp (-(2*iidEntropy w X n)) ≤ ε := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    rw [mul_one_div,div_le_iff₀ hε] at hx
    linarith only [hx]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hu 1)
    (half_pos (log_pos (lt_add_of_pos_right _ (by positivity)))).le).trans_lt
      (iid_increment w X hw hs he hn)

end EntropySecondOrder
