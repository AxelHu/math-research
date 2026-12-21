import LocalPollard.PeriodicScoreReduction

/-! Supporting lines for the clipped cost. The marginal is a maximizer on
an interval independent of the first coordinate, including at saturation. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

variable {p q a x y c : ℝ}

theorem arcCost_swap (p q a : ℝ) : arcCost p q a = arcCost q p a := by
  unfold arcCost
  rw [min_comm p q,add_comm p q]

theorem arcCost_turn (p q a : ℝ) : arcCost p q a = arcCost a p q := by
  have he : p+q+a-1 = a+p+q-1 := by ring
  unfold arcCost
  rw [he]
  simp only [min_assoc,min_comm,min_left_comm]

theorem marginal_bounds (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) (p : ℝ) :
    marginal p q a ∈ Icc (max (q+a-1) 0) (min q a) := by
  have hl : max (q+a-1) 0 ≤ min q a :=
    max_le (le_min (by linarith only [ha.2]) (by linarith only [hq.2]))
      (le_min hq.1 ha.1)
  exact ⟨le_max_left _ _, max_le hl (min_le_left _ _)⟩

theorem marginal_nn (p q a : ℝ) : 0 ≤ marginal p q a :=
  le_trans (le_max_right _ _) (le_max_left _ _)

theorem arcCost_as_marginal (hp : 0 ≤ p) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    arcCost p q a = marginal p q a * (p+q+a-1-marginal p q a) := by
  have he : q+a-1 ≤ min q a := le_min (by linarith only [ha.2]) (by linarith only [hq.2])
  unfold arcCost marginal
  rw [min_assoc p q, ← min_assoc q a]
  rcases le_total p (q+a-1) with h|h
  · have ht : p ≤ min (min q a) ((p+q+a-1)/2) :=
      le_min (h.trans he) (by linarith only [h])
    have hu : min (min q a) ((p+q+a-1)/2) ≤ q+a-1 :=
      min_le_of_right_le (by linarith only [h])
    rw [min_eq_left ht,max_eq_right hp,max_eq_left (hp.trans h),max_eq_left hu]
    ring
  have ht : min (min q a) ((p+q+a-1)/2) ≤ p := min_le_of_right_le (by linarith only [h])
  have hb : q+a-1 ≤ min (min q a) ((p+q+a-1)/2) := le_min he (by linarith only [h])
  rw [min_eq_right ht,max_assoc,
    max_eq_right (hb.trans (le_max_right 0 _))]

theorem arcCost_trial (hp : 0 ≤ p) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (max (q+a-1) 0) (min q a)) :
    x*(p+q+a-1-x) ≤ arcCost p q a := by
  rw [arcCost_as_marginal hp hq ha,marginal]
  rcases le_total (min q a) ((p+q+a-1)/2) with ht|ht
  · rw [min_eq_left ht,max_eq_right (hx.1.trans hx.2)]
    linarith only [mul_nonneg (sub_nonneg.mpr hx.2)
      (show 0 ≤ p+q+a-1-min q a-x by linarith only [hx.2,ht])]
  rw [min_eq_right ht]
  rcases le_total (max (q+a-1) 0) ((p+q+a-1)/2) with hl|hl
  · rw [max_eq_right hl]
    linarith only [sq_nonneg (x-(p+q+a-1)/2)]
  rw [max_eq_left hl]
  linarith only [mul_nonneg (sub_nonneg.mpr hx.1)
    (show 0 ≤ x+max (q+a-1) 0-(p+q+a-1) by linarith only [hx.1,hl])]

theorem arcCost_support (hp : 0 ≤ p) (hx : 0 ≤ x) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    arcCost p q a + (x-p)*marginal p q a ≤ arcCost x q a := by
  have ht := arcCost_trial hx hq ha (marginal_bounds hq ha p)
  rw [arcCost_as_marginal hp hq ha]
  linarith only [ht]

theorem arcCost_mono (hp : 0 ≤ p) (hpx : p ≤ x) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) : arcCost p q a ≤ arcCost x q a := by
  have ht := arcCost_support hp (hp.trans hpx) hq ha
  linarith only [ht,mul_nonneg (sub_nonneg.mpr hpx) (marginal_nn p q a)]

theorem arcCost_zero (q a : ℝ) : arcCost 0 q a = 0 := by
  unfold arcCost
  rw [max_eq_left ((min_le_left _ _).trans (min_le_left _ _))]
  ring

theorem arcCost_bounds (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) : arcCost p q a ∈ Icc (0 : ℝ) 1 := by
  constructor
  · simpa only [arcCost_zero] using arcCost_mono le_rfl hp.1 hq ha
  rw [arcCost_as_marginal hp.1 hq ha]
  have he : p+q+a-1 ≤ 2 := by linarith only [hp.2,hq.2,ha.2]
  linarith only [mul_le_mul_of_nonneg_left he (marginal_nn p q a),
    sq_nonneg (marginal p q a-1)]

private theorem max_shift {u v r s : ℝ} (hu : u ≤ r+c) (hv : v ≤ s+c) :
    max u v ≤ max r s + c := by
  exact max_le (hu.trans (add_le_add_left (le_max_left r s) _))
    (hv.trans (add_le_add_left (le_max_right r s) _))

private theorem min_shift {u v r s : ℝ} (hu : u ≤ r+c) (hv : v ≤ s+c) :
    min u v ≤ min r s + c := by
  rcases le_total r s with h|h
  · rw [min_eq_left h]
    exact min_le_of_left_le hu
  · rw [min_eq_right h]
    exact min_le_of_right_le hv

/-- A directed bound. In particular changing the first coordinate alone
costs half the increase, and changing the others costs at most their sum. -/
theorem marginal_shift {b : ℝ} (hc : 0 ≤ c)
    (hq : y ≤ q+c) (ha : b ≤ a+c) (hs : y+b ≤ q+a+c)
    (ht : x+y+b ≤ p+q+a+2*c) :
    marginal x y b ≤ marginal p q a + c := by
  unfold marginal
  exact max_shift (max_shift (by linarith only [hs]) (by linarith only [hc]))
    (min_shift (min_shift hq ha) (by linarith only [ht]))

end LocalPollard.PeriodicScore
