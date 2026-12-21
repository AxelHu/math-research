import CutOverlaps.Ledger
import CutOverlaps.Experiment
import MobiusOverlaps.Prefix

/-! Word probabilities and surprises in bits. A direct estimate
of the truncated first moment suffices, even for a stationary law
with no lower bound on individual long-word probabilities. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

def bits (z : ℝ) := -Real.log z / Real.log 2

theorem bits_nonneg {z : ℝ} (h : 0 ≤ z) (u : z ≤ 1) : 0 ≤ bits z :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos h u)) log_two_pos.le

theorem tail_point {z L : ℝ} (hz : 0 ≤ z) :
    z * (if L < bits z then bits z else 0) ≤
      2 / Real.log 2 * Real.exp (-(L * Real.log 2)/2) := by
  have h := log_two_pos
  rcases hz.eq_or_lt with rfl | p
  · rw [zero_mul]
    positivity
  split_ifs with t
  · have a : Real.log z / 2 ≤ -(L * Real.log 2)/2 := by
      have b := (lt_div_iff₀ h).mp t
      linarith
    calc
      _ = 2 / Real.log 2 * (Real.exp (Real.log z) * (-Real.log z/2)) := by
        rw [Real.exp_log p,bits]
        ring
      _ ≤ 2 / Real.log 2 * (Real.exp (Real.log z) * Real.exp (-Real.log z/2)) := by
        have b := Real.add_one_le_exp (-Real.log z/2)
        have c : -Real.log z/2 ≤ Real.exp (-Real.log z/2) := by linarith
        gcongr
      _ = 2 / Real.log 2 * Real.exp (Real.log z/2) := by
        rw [←Real.exp_add,show Real.log z + -Real.log z/2 = Real.log z/2 by ring]
      _ ≤ _ := by gcongr
  · rw [mul_zero]
    positivity

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] (p : Process A)

def wordProb {n : ℕ} (w : Word A n) := p.law.real (wordEvent w)

def information (n : ℕ) (x : Path A) := bits (wordProb p (block 0 n x))

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem word_bound {n : ℕ} (w : Word A n) : wordProb p w ≤ 1 :=
  (measureReal_mono (subset_univ _)).trans_eq probReal_univ

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem information_nonneg (n : ℕ) (x : Path A) : 0 ≤ information p n x :=
  bits_nonneg measureReal_nonneg (word_bound _ _)

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem information_depends (n : ℕ) : Depends n (information p n) :=
  fun _ _ e => congrArg (fun w => bits (wordProb p w)) e

theorem spill_integrable (n : ℕ) (L : ℝ) : Integrable (spill (information p n) L) p.law := by
  have h : Depends n (spill (information p n) L) := by
    intro x y e
    rw [spill,spill,information_depends p n e]
  exact h.integrable p.law

theorem word_mean {n : ℕ} (f : Word A n → ℝ) :
    (∫ x, f (block 0 n x) ∂p.law) = ∑ w : Word A n, wordProb p w * f w := by
  have h : Depends n (fun x => f (block 0 n x)) := fun _ _ e => congrArg f e
  rw [integrate_prefix n (h.integrable p.law)]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e : EqOn (fun x => f (block 0 n x)) (fun _ => f w) (wordEvent w) :=
    fun _ hx => congrArg f hx
  change (∫ x in wordEvent w, f (block 0 n x) ∂p.law) = _
  rw [setIntegral_congr_fun (word_measurable w) e,setIntegral_const,smul_eq_mul,wordProb]

theorem word_tail (n : ℕ) (L : ℝ) :
    (∫ x, spill (information p n) L x ∂p.law) ≤
      (Fintype.card A:ℝ)^n * (2 / Real.log 2 * Real.exp (-(L * Real.log 2)/2)) := by
  let f (w : Word A n) := if L < bits (wordProb p w) then bits (wordProb p w) else 0
  change (∫ x, f (block 0 n x) ∂p.law) ≤ _
  rw [word_mean]
  calc
    _ ≤ ∑ _ : Word A n, (2 / Real.log 2 * Real.exp (-(L * Real.log 2)/2)) :=
      Finset.sum_le_sum fun w _ => tail_point measureReal_nonneg
    _ = _ := by simp [Word]

end CutOverlaps
