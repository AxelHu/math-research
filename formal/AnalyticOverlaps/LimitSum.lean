import AnalyticOverlaps.LimitScale

/-! The constants in the summation. The estimate is uniform in the
last level m and needs no summability assumption on the errors. -/

noncomputable section
namespace AnalyticOverlaps.Limit
open AnalyticOverlaps.Slot Finset Real Filter
open scoped Topology

variable {e : ℕ → ℝ} {a n : ℕ} {c C J : ℝ}

lemma error_nonneg (he : Antitone e) (ht : Tendsto e atTop (𝓝 0)) (j : ℕ) :
    0 ≤ e j := by
  exact le_of_tendsto_of_tendsto ht tendsto_const_nhds
    ((eventually_ge_atTop j).mono fun _ h => he h)

/-- A three-term potential telescopes the total cost, even for errors
converging to zero at an arbitrarily slow rate. -/
lemma sum_drops (he : Antitone e) (he0 : ∀ j, 0 ≤ e j)
    (ha : 1 ≤ a) (hc : 0 ≤ c) (hn : 1 ≤ c*n) (m : ℕ) :
    ∑ r ∈ range m, drop e c (scale a n r) ≤ 3 * e (low c (scale a n 0)) := by
  let u := fun r => e (low c (scale a n r))
  let v := fun r => u r + u (r+1) + u (r+2)
  have hu : Antitone u := fun _ _ h => he (low_mono hc (scale_mono a n h))
  have hv (r : ℕ) : drop e c (scale a n r) ≤ v r - v (r+1) := by
    have hb : u (r+3) ≤ e (scale a n r ^ 7) := he (three_steps ha hc hn r)
    change u r - e (scale a n r ^ 7) ≤
      u r + u (r+1) + u (r+2) - (u (r+1) + u (r+2) + u (r+3))
    linarith only [hb]
  have hv0 : 0 ≤ v m :=
    add_nonneg (add_nonneg (he0 _) (he0 _)) (he0 _)
  refine (sum_le_sum fun r (_ : r ∈ range m) => hv r).trans ?_
  rw [sum_range_sub']
  change v 0 - v m ≤ 3 * u 0
  apply (sub_le_self _ hv0).trans
  unfold v
  linarith only [hu (show 0 ≤ 0+1 from Nat.zero_le _), hu (show 0 ≤ 0+2 from Nat.zero_le _)]

lemma sum_inverse_width (m : ℕ) :
    ∑ r ∈ range m, (width r : ℝ)⁻¹ ≤ 2 := by
  let v := fun r => 2 * (width r : ℝ)⁻¹
  have hd (r : ℕ) : (width r : ℝ)⁻¹ = v r - v (r+1) := by
    simp only [v, width, Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_inv]
    ring
  calc
    _ = ∑ r ∈ range m, (v r - v (r+1)) := sum_congr rfl fun r _ => hd r
    _ = v 0 - v m := sum_range_sub' v m
    _ ≤ 2 := by
      have h : 0 ≤ v m := by unfold v; positivity
      exact (sub_le_self (v 0) h).trans_eq (by simp [v, width])

/-- Divide by the number of slots only after absorbing the relative
loss. The constant cost J is then summable over all levels. -/
lemma rescale {h Z d loss : ℝ} {r : ℕ} (hh : 0 ≤ h)
    (hloss : loss ≤ 1/2) (hl : (1-loss) * width r * h ≤ Z)
    (hu : Z ≤ C * (budget a n r : ℝ) * d + J) :
    h ≤ 2*C*a*n*d + (2*J)*(width r : ℝ)⁻¹ := by
  have hk : 0 < (width r : ℝ) := by exact_mod_cast width_pos r
  have hhalf : (1/2 : ℝ) * width r * h ≤ C * (budget a n r : ℝ) * d + J := by
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show (1/2 : ℝ) ≤ 1-loss by linarith) hk.le) hh).trans (hl.trans hu)
  apply le_of_mul_le_mul_right _ hk
  rw [add_mul, mul_assoc (2*J), inv_mul_cancel₀ hk.ne', mul_one]
  simp only [budget, Nat.cast_mul] at hhalf
  linarith only [hhalf]

def totalCost (C J c : ℝ) (e : ℕ → ℝ) (a n : ℕ) :=
  6*C*a*n * e (low c (scale a n 0)) + 4*J

lemma sum_levels {h Z : ℕ → ℝ} {loss : ℝ}
    (he : Antitone e) (he0 : ∀ j, 0 ≤ e j)
    (ha : 1 ≤ a) (hc : 0 ≤ c) (hn : 1 ≤ c*n)
    (hC : 0 ≤ C) (hJ : 0 ≤ J)
    (hh : ∀ r, 0 ≤ h r) (hloss : loss ≤ 1/2)
    (hl : ∀ r, (1-loss) * width r * h r ≤ Z r)
    (hu : ∀ r, Z r ≤ C * (budget a n r : ℝ) * drop e c (scale a n r) + J)
    (m : ℕ) :
    ∑ r ∈ range m, h r ≤ totalCost C J c e a n := by
  refine (sum_le_sum fun r (_ : r ∈ range m) =>
    rescale (hh r) hloss (hl r) (hu r)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (sum_drops he he0 ha hc hn m)
    (show 0 ≤ 2*C*a*n by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (sum_inverse_width m)
    (show 0 ≤ 2*J by positivity)
  exact (add_le_add h₁ h₂).trans_eq (by unfold totalCost; ring)

end AnalyticOverlaps.Limit
