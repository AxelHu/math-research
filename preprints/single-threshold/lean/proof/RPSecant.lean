import LatticeRead.Recursion

/-! # Secant inequalities for losses with no differentiation under an integral -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead.RightPhase

variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ}
variable {h : ℝ} {C H B : ℝ → ℝ}

/-- The loss in the cap, divided by the cap height. -/
def densityLoss (p : L → ℝ) (m : L → ℤ) (h : ℝ) (C : ℝ → ℝ) (t : ℝ) :=
  exp (-t)*gap p m h C t

lemma low_left (d : Data p m h C H B) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (exp r-1)*B t ≤ exp r*C t - C (t+r) := by
  have he := d.bounds.upper t r hr
  have hl := congrArg (fun z ↦ (exp r-1)*z) (d.split t)
  change (exp r-1)*C t = (exp r-1)*(B t+H t) at hl
  linarith only [he,hl]

lemma low_right (d : Data p m h C H B) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    exp r*C t - C (t+r) ≤ (exp r-1)*B (t+r) := by
  have he := d.bounds.lower t r hr
  have hl := congrArg (fun z ↦ (exp r-1)*z) (d.split (t+r))
  change (exp r-1)*C (t+r) = (exp r-1)*(B (t+r)+H (t+r)) at hl
  linarith only [he,hl]

lemma secant_budget (d : Data p m h C H B) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (exp r-1) * (gap p m h B t - (B (t+r) - B t)) ≤
       exp r*gap p m h C t - gap p m h C (t+r) := by
  let y := fun i ↦ t + (m i:ℝ)*h
  have hs :
      (exp r-1)*(∑ i, p i * B (y i)) ≤
       exp r*(∑ i, p i * C (y i)) - ∑ i, p i * C (t+r+m i*h) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [add_right_comm t r, mul_left_comm (exp r-1),mul_left_comm (exp r),← mul_sub]
    exact mul_le_mul_of_nonneg_left (low_left d _ hr) (d.walk.pos _).le
  unfold y at hs
  unfold gap
  linarith only [hs,low_right d t hr]

theorem tilted_budget (d : Data p m h C H B) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    exp (-t)*(1-exp (-r)) * (gap p m h B t - (B (t+r) - B t)) ≤
      densityLoss p m h C t - densityLoss p m h C (t+r) := by
  have he := mul_le_mul_of_nonneg_left (secant_budget d t hr) (exp_pos (-(t+r))).le
  have hx : exp (-(t+r))*exp r = exp (-t) := by rw [← exp_add]; congr 1; ring
  have hy : exp (-t)*exp (-r) = exp (-(t+r)) := by rw [← exp_add]; congr 1; ring
  rw [← mul_assoc _ (exp r-1),mul_sub _ (exp r) 1,hx,mul_one,
    mul_sub _ (exp r * gap p m h C t),← mul_assoc,hx] at he
  rw [mul_sub _ (1:ℝ) (exp (-r)),mul_one,hy]
  exact he

lemma budget_relax (d : Data p m h C H B) {x t r : ℝ} (hx : x ≤ t) (hr : 0 ≤ r) :
    densityLoss p m h C (t+r) - densityLoss p m h C t ≤
      exp (-x)*r*(B (t+r)-B t) := by
  have hl : 0 ≤ 1-exp (-r) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have hu : 1-exp (-r) ≤ r := by linarith only [add_one_le_exp (-r)]
  have hz : 0 ≤ gap p m h B t := sub_nonneg.mpr (d.small.below t)
  have hs : 0 ≤ B (t+r)-B t := sub_nonneg.mpr
    (d.small.mono (le_add_of_nonneg_right hr))
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_mul (exp_le_exp.mpr (neg_le_neg hx)) hu hl (exp_pos _).le) hs
  have hp := mul_nonneg (mul_nonneg (exp_pos (-t)).le hl) hz
  linarith only [tilted_budget d t hr,hp,hc]

lemma subdivision (d : Data p m h C H B) (x : ℝ) {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    densityLoss p m h C (x+j*r)-densityLoss p m h C x ≤
       exp (-x)*r*(B (x+j*r)-B x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hx : x ≤ x+j*r := le_add_of_nonneg_right (by positivity)
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
    linarith only [ih,budget_relax d hx hr]

theorem loss_decreasing (d : Data p m h C H B) :
    Antitone (densityLoss p m h C) := by
  intro x y hxy
  by_contra! hh
  let c := densityLoss p m h C y - densityLoss p m h C x
  have hc : 0 < c := sub_pos.mpr hh
  obtain ⟨j,hj⟩ := exists_nat_gt (max 0 (exp (-x)*(y-x)*(B y-B x)/c))
  have h0 : 0 < (j:ℝ) := lt_of_le_of_lt (le_max_left _ _) hj
  have h1 := (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right _ _) hj)
  let r := (y-x)/j
  have hv := subdivision d x (show 0 ≤ r from div_nonneg (sub_nonneg.mpr hxy) h0.le) j
  have he : x+j*r=y := by unfold r; field_simp; ring
  rw [he] at hv
  change c ≤ _ at hv
  have h2 := mul_le_mul_of_nonneg_left hv h0.le
  have h3 : (j:ℝ)*(exp (-x)*r*(B y-B x))=exp (-x)*(y-x)*(B y-B x) := by
    unfold r
    field_simp
  rw [h3] at h2
  exact (not_lt_of_ge h2) h1

end LatticeRead.RightPhase
end
