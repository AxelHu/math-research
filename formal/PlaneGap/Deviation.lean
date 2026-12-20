import PlaneGap.Moment

/-! Lower tails for sums of reports when their conditional entropies
have a uniform lower bound. -/

noncomputable section

namespace PlaneGap.Reports

open Finset Real

variable {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq C]
    (R : Reports A B C) (P : Law A)

def deficit (d : ℝ) (n : ℕ) (x : A) :=
  n * d - ∑ j ∈ range n, R.info P j x

omit [Fintype B] in
theorem deficit_succ (d : ℝ) (n : ℕ) (x : A) :
    R.deficit P d (n+1) x = R.deficit P d n x + (d - R.info P n x) := by
  simp only [deficit, sum_range_succ, Nat.cast_add, Nat.cast_one]
  ring

theorem mgf (d L θ : ℝ) (ht : 0 ≤ θ) (hl : θ*L ≤ 1) (n : ℕ)
    (hb : ∀ j, j < n → ∀ x, |d - R.info P j x| ≤ L)
    (hm : ∀ j, j < n → ∀ b,
      ∑ x with R.history j x = b, P.p x * (d - R.info P j x) ≤ 0) :
    P.avg (fun x => exp (θ * R.deficit P d n x)) ≤ exp (n * (θ * L)^2) := by
  induction n with
  | zero =>
    simp [deficit, Law.avg_const]
  | succ n ih =>
    let w := fun x => exp (θ * R.deficit P d n x)
    have hr : ∀ x y, R.history n x = R.history n y → w x = w y := by
      intro x y h
      have hxy := R.cumulative_reads P n ((R.before n).mpr h)
      simp only [w,deficit,hxy]
    have hs := P.moment_step (R.history n) w (fun x => d - R.info P n x)
      (fun _ => (exp_pos _).le) hr (hm n (Nat.lt_succ_self n)) θ L ht hl
      (hb n (Nat.lt_succ_self n))
    have hi := ih (fun j hj => hb j (Nat.lt_succ_of_lt hj))
      (fun j hj => hm j (Nat.lt_succ_of_lt hj))
    have he (x : A) : exp (θ * R.deficit P d (n+1) x) =
        w x * exp (θ * (d - R.info P n x)) := by
      rw [R.deficit_succ, mul_add, exp_add]
    simp_rw [he]
    rw [Nat.cast_succ, add_mul, one_mul, exp_add]
    exact hs.trans (mul_le_mul_of_nonneg_right hi (exp_pos _).le)

theorem lower_tail (d L θ t : ℝ) (ht : 0 ≤ θ) (hl : θ*L ≤ 1) (n : ℕ)
    (hb : ∀ j, j < n → ∀ x, |d - R.info P j x| ≤ L)
    (hm : ∀ j, j < n → ∀ b,
      ∑ x with R.history j x = b, P.p x * (d - R.info P j x) ≤ 0) :
    (∑ x with (∑ j ∈ range n, R.info P j x) ≤ n*d - t, P.p x) ≤
      exp (n*(θ*L)^2 - θ*t) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _), sum_mul]
  apply le_trans _ (R.mgf P d L θ ht hl n hb hm)
  calc
    _ ≤ ∑ x with (∑ j ∈ range n, R.info P j x) ≤ n*d - t,
        P.p x * exp (θ * R.deficit P d n x) := by
      apply sum_le_sum
      intro x hx
      have hx' := (mem_filter.mp hx).2
      apply mul_le_mul_of_nonneg_left _ (P.nonneg x)
      apply exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by unfold deficit; linarith) ht
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => mul_nonneg (P.nonneg x) (exp_pos _).le)

end PlaneGap.Reports
