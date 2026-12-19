import PeakCoeff.Tripling
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! The supremum over all real initial angles and its limit for the
actual sequence of phases mπ/2. This keeps the finite-horizon boundary term. -/

noncomputable section
namespace PeakCoeff

open Real Finset Filter Topology

def ternarySum (m n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range n, 2 * cos (3^j*x - m*(π/2))

def ternaryLimit (m : ℕ) : ℝ := if Even m then 2 else √2

theorem shift_phase (m n : ℕ) (x : ℝ) :
    ternarySum (m+2) n (x+π) = ternarySum m n x := by
  unfold ternarySum
  refine Finset.sum_congr rfl ?_
  intro j _
  obtain ⟨k,hk⟩ := ((show Odd (3:ℕ) by decide).pow : Odd ((3:ℕ)^j))
  have he : (3:ℝ)^j=2*(k:ℝ)+1 := by exact_mod_cast hk
  rw [show (3:ℝ)^j*(x+π)-((m+2:ℕ):ℝ)*(π/2) =
    (3:ℝ)^j*x - (m:ℝ)*(π/2) + k*(2*π) by push_cast; rw [he]; ring]
  rw [Real.cos_add_nat_mul_two_pi]

theorem ternary_bounds (m n : ℕ) :
    (∀ x, ternarySum m n x ≤ n * ternaryLimit m + 1) ∧
    ∃ x, ternarySum m n x = n * ternaryLimit m := by
  induction m using Nat.twoStepInduction with
  | zero =>
    have h (x : ℝ) : ternarySum 0 n x = ∑ j ∈ range n, 2 * cos (3^j*x) := by
      simp [ternarySum]
    rw [show ternaryLimit 0 = 2 by simp [ternaryLimit]]
    constructor
    · intro x
      exact (h x).le.trans ((even_sharp n).1 x |>.trans (by linarith))
    · exact ⟨0,(h 0).trans (even_sharp n).2⟩
  | one =>
    have h (x : ℝ) : ternarySum 1 n x = ∑ j ∈ range n, 2 * sin (3^j*x) := by
      simp [ternarySum,Real.cos_sub_pi_div_two]
    rw [show ternaryLimit 1 = √2 by simp [ternaryLimit]]
    constructor
    · intro x
      rw [h]
      exact (odd_horizon x n).trans
        (by linarith only [Real.sin_le_one x, Real.neg_one_le_sin (3^n*x)])
    · exact ⟨π/4,(h _).trans (odd_sharp n)⟩
  | more m ih _ =>
    rw [show ternaryLimit (m+2) = ternaryLimit m by simp [ternaryLimit,Nat.even_add]]
    constructor
    · intro x
      have h := shift_phase m n (x-π)
      rw [sub_add_cancel] at h
      exact h.le.trans (ih.1 _)
    · obtain ⟨x,hx⟩ := ih.2
      exact ⟨x+π,(shift_phase m n x).trans hx⟩

def ternaryOptimum (m n : ℕ) := sSup (Set.range (ternarySum m n))

theorem ternary_optimum_limit (m : ℕ) :
    Tendsto (fun n : ℕ => ternaryOptimum m n / n) atTop (𝓝 (ternaryLimit m)) := by
  have upper : Tendsto (fun n : ℕ => ternaryLimit m + 1/(n:ℝ)) atTop (𝓝 (ternaryLimit m)) := by
    simpa only [add_zero] using
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (ternaryLimit m)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hu : ∀ y ∈ Set.range (ternarySum m n), y ≤ n * ternaryLimit m + 1 := by
      rintro _ ⟨x,rfl⟩
      exact (ternary_bounds m n).1 x
    obtain ⟨x,hx⟩ := (ternary_bounds m n).2
    rw [le_div_iff₀ (by positivity : (0:ℝ)<n),mul_comm,← hx]
    exact le_csSup ⟨_,hu⟩ (Set.mem_range_self x)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (by positivity : (0:ℝ)<n),add_mul,
      div_mul_cancel₀ _ (by positivity : (n:ℝ)≠0),mul_comm]
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨x,rfl⟩
    exact (ternary_bounds m n).1 x

end PeakCoeff
