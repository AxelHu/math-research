import QuarterGap.Entropy

/-! The proposed duration is computed from a cell probability.
Its expectation is bounded using the number of nonempty cells. -/

noncomputable section

namespace QuarterGap

open Finset Real

def bits (n : ℕ) : ℝ := n * log 2

theorem logTwo : 0 < log (2 : ℝ) := log_pos (by norm_num)

theorem bits_nonneg (n : ℕ) : 0 ≤ bits n := mul_nonneg (Nat.cast_nonneg _) logTwo.le

theorem bits_mono : Monotone bits :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) logTwo.le

theorem bits_exp (n : ℕ) : exp (bits n) = (2 : ℝ)^n := by
  rw [bits,exp_nat_mul,exp_log (by norm_num : (0 : ℝ) < 2)]

namespace Law

variable {A I : Type*} [Fintype A] [DecidableEq I]

def bucket (P : Law A) (X : A → I) (k : ℕ) (a : A) : ℕ :=
  ⌊(bits k - P.info X a) / log 2⌋₊

theorem bucket_le (P : Law A) (X : A → I) (k : ℕ) (a : A) :
    P.bucket X k a ≤ k := by
  have h : (bits k - P.info X a) / log 2 ≤ k := by
    rw [div_le_iff₀ logTwo]
    exact sub_le_self _ (P.info_nonneg _ _)
  exact (Nat.floor_mono h).trans_eq (Nat.floor_natCast k)

theorem bucket_in (P : Law A) (X : A → I) (k : ℕ) (a : A) :
    P.bucket X k a ∈ range (k+1) :=
  mem_range.mpr (Nat.lt_succ_of_le (P.bucket_le _ _ _))

theorem cell_bound (P : Law A) (X : A → I) (k : ℕ) (a : A) :
    P.mass X (X a) ≤ exp (bits (P.bucket X k a) + log 2 - bits k) := by
  have h := (div_lt_iff₀ logTwo).mp (Nat.lt_floor_add_one ((bits k - P.info X a) / log 2))
  rw [← exp_log (P.mass_pos X a), exp_le_exp]
  change bits k - -log (P.mass X (X a)) < (↑(P.bucket X k a) + 1) * log 2 at h
  unfold bits at *
  linarith

theorem bucket_error (P : Law A) (X : A → I) (k : ℕ) (a : A) :
    P.info X a + bits (P.bucket X k a) - bits k ≤ exp (-bits k) / P.mass X (X a) := by
  rcases le_total (P.info X a) (bits k) with h | h
  · have hb := (le_div_iff₀ logTwo).mp
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr h) logTwo.le))
    change bits (P.bucket X k a) ≤ bits k - P.info X a at hb
    exact (show P.info X a + bits (P.bucket X k a) - bits k ≤ 0 by linarith).trans
      (div_nonneg (exp_pos _).le (P.mass_nonneg _ _))
  · have hb : P.bucket X k a = 0 :=
      Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) logTwo.le)
    have hu := log_le_sub_one_of_pos (div_pos (exp_pos (-bits k)) (P.mass_pos X a))
    rw [log_div (exp_pos _).ne' (P.mass_pos X a).ne',log_exp] at hu
    rw [hb, show bits 0 = 0 by simp [bits],info]
    linarith

theorem bucket_mean (P : Law A) (X : A → I) (k : ℕ) :
    P.entropy X + P.avg (fun a => bits (P.bucket X k a)) - bits k ≤
      (univ.image X).card * exp (-bits k) := by
  have h := P.avg_mono (P.bucket_error X k)
  rw [avg_sub,avg_add,avg_const,P.avg_of_mass X (fun _ => exp (-bits k))] at h
  simpa only [sum_const,nsmul_eq_mul,entropy] using h

end Law

end QuarterGap
