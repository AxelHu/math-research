import SharpRemainder.OrbitMass

/-! Summability of the logarithmic product, with an explicit bound on
every discarded tail. -/

noncomputable section
namespace SharpRemainder.Law.State

variable (x : State)

theorem log_small : x.L ≤ x.b^2/x.lam := by
  have hg : 0 < gen x.u x.ζ x.xs :=
    lt_of_lt_of_le zero_lt_one (gen_ge_one x.hz x.atoms x.u_pos.le)
  have he := Real.log_le_log hg (gen_exp x.atoms x.u_pos.le)
  rw [Real.log_exp] at he
  change Real.log (gen x.u x.ζ x.xs) ≤ x.b*x.u at he
  have hb : Real.log x.lam ≤ -x.b := by
    have h := Real.log_le_sub_one_of_pos x.lam_pos
    unfold lam at h ⊢
    linarith
  rw [L_formula]
  calc
    _ ≤ -x.b + x.b*x.u := add_le_add hb he
    _ = x.b^2/x.lam := by
      unfold u
      field_simp [x.lam_pos.ne']
      unfold lam
      ring

theorem budget : x.L + x.evolve.b/x.evolve.lam ≤ x.b/x.lam := by
  calc
    _ ≤ x.b^2/x.lam + x.evolve.b/x.lam := add_le_add x.log_small
      (div_le_div_of_nonneg_left x.evolve.b_nn x.lam_pos x.next_lam)
    _ ≤ _ := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith [x.next_small]) x.lam_pos.le

theorem range_budget (n : ℕ) : (∑ i ∈ Finset.range n, (x.run i).L)
    + (x.run n).b/(x.run n).lam ≤ x.b/x.lam := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [Finset.sum_range_succ, run]
    linarith [(x.run n).budget]

theorem range_bound (n : ℕ) :
    (∑ i ∈ Finset.range n, (x.run i).L) ≤ x.b/x.lam := by
  linarith [x.range_budget n, div_nonneg (x.run n).b_nn (x.run n).lam_pos.le]

theorem log_summable : Summable (fun i => (x.run i).L) :=
  summable_of_sum_range_le (fun i => (x.run i).log_nn) x.range_bound

def S := ∑' i, (x.run i).L

theorem sum_le : x.S ≤ x.b/x.lam :=
  x.log_summable.tsum_le_of_sum_range_le x.range_bound

theorem sum_nn : 0 ≤ x.S := tsum_nonneg (fun i => (x.run i).log_nn)

end SharpRemainder.Law.State
