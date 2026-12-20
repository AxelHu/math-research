import DependentRotations.WeakStep

/-!
# A double exponential schedule for the correction step
-/

noncomputable section
namespace DependentRotations.Mixing

def netTolerance (L : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-2*L - 2*(3/2:ℝ)^n)

variable {L A η B m : ℝ}

theorem netTolerance_pos (L : ℝ) (n : ℕ) : 0 < netTolerance L n :=
  Real.exp_pos _

theorem netTolerance_le_one (hL : 0 ≤ L) (n : ℕ) : netTolerance L n ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have ht : 0 < (3/2:ℝ)^n := by positivity
  linarith

theorem netTolerance_mono (n : ℕ) : netTolerance L n ≤ netTolerance L 0 := by
  apply Real.exp_le_exp.mpr
  have ht : 1 ≤ (3/2:ℝ)^n := one_le_pow₀ (by norm_num)
  rw [pow_zero]
  linarith

theorem netTolerance_gain (hA : A < Real.exp L) (n : ℕ) :
    A * netTolerance L n * Real.sqrt (netTolerance L n) < netTolerance L (n+1) := by
  have hs : Real.sqrt (netTolerance L n) = Real.exp (-L - (3/2:ℝ)^n) := by
    unfold netTolerance
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  rw [hs]
  apply lt_of_lt_of_eq (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right hA (netTolerance_pos L n)) (Real.exp_pos _))
  unfold netTolerance
  rw [← Real.exp_add, ← Real.exp_add,pow_succ]
  congr 1
  ring

theorem netTolerance_target (hL : 0 ≤ L) (hm : 0 < m)
    {n : ℕ} (h : B * Real.log m ≤ (3/2:ℝ)^n) : netTolerance L n ≤ m^(-B) := by
  rw [Real.rpow_def_of_pos hm]
  apply Real.exp_le_exp.mpr
  have ht : 0 < (3/2:ℝ)^n := by positivity
  linarith

theorem netTolerance_start (A : ℝ) (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧ A < Real.exp L ∧ netTolerance L 0 ≤ η := by
  let L := max 0 (max A (-Real.log η))
  have hL : 0 ≤ L := le_max_left _ _
  have hA : A ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have he : -Real.log η ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,hL,lt_of_lt_of_le (by linarith) (Real.add_one_le_exp L),?_⟩
  apply le_trans _ (Real.exp_log hη).le
  apply Real.exp_le_exp.mpr
  rw [pow_zero]
  linarith

end DependentRotations.Mixing
