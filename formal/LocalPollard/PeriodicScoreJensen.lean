import LocalPollard.PeriodicScoreGlobal

/-! Algebraic reduction of the two endpoint penalties.
The difference of truncated squares is a supremum of affine functions
on a compact interval, with an explicit witness for its supporting line. -/

open Set
noncomputable section

namespace LocalPollard.PeriodicScore

private def cap (a x : ℝ) : ℝ := (max x 0)^2 - (max (x-a) 0)^2

private theorem cap_lower {r a : ℝ} (hr : r ∈ Icc (0 : ℝ) a) (x : ℝ) :
    2*x*r-r^2 ≤ cap a x := by
  unfold cap
  rcases le_total x 0 with hx|hx
  · rw [max_eq_right hx, max_eq_right (by linarith only [hr.1,hr.2,hx] : x-a ≤ 0)]
    linarith only [mul_nonpos_of_nonpos_of_nonneg hx hr.1, sq_nonneg r]
  rw [max_eq_left hx]
  rcases le_total x a with ha|ha
  · rw [max_eq_right (sub_nonpos.mpr ha)]
    linarith only [sq_nonneg (x-r)]
  rw [max_eq_left (sub_nonneg.mpr ha)]
  have hp : 0 ≤ 2*x-a-r := by linarith only [hr.2,ha]
  linarith only [mul_nonneg (sub_nonneg.mpr hr.2) hp]

private theorem cap_support {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    ∃ r ∈ Icc (0 : ℝ) a, cap a x = 2*x*r-r^2 := by
  unfold cap
  rcases le_total x 0 with hx|hx
  · refine ⟨0, ⟨le_rfl,ha⟩, ?_⟩
    rw [max_eq_right hx, max_eq_right (by linarith only [ha,hx] : x-a ≤ 0)]
    ring
  rw [max_eq_left hx]
  rcases le_total x a with hu|hu
  · refine ⟨x, ⟨hx,hu⟩, ?_⟩
    rw [max_eq_right (sub_nonpos.mpr hu)]
    ring
  refine ⟨a, ⟨ha,le_rfl⟩, ?_⟩
  rw [max_eq_left (sub_nonneg.mpr hu)]
  ring

/-- The nonnegative correction term in the formula for H. -/
def penalty (θ z v : ℝ) : ℝ :=
  ((max (2*z+θ-v) 0)^2 - (max (2*z-θ-v) 0)^2 - (max (θ-v) 0)^2)/4

def wing (θ z v : ℝ) : ℝ := θ*z*(1-v+z)-penalty θ z v

def pairScore (θ z v w : ℝ) : ℝ := wing θ z v + wing θ z w

def adjustedScore (θ z v w : ℝ) : ℝ := pairScore θ z v w - θ*z*(1+2*z-v-w)

/-- The three-variable region automatically enforces all upper bounds by one. -/
def Feasible (z v w : ℝ) : Prop := 0 ≤ z ∧ z ≤ v ∧ z ≤ w ∧ v+w ≤ 1+z

def scoreSet (F : ℝ → ℝ → ℝ → ℝ) : Set ℝ :=
  {r | ∃ z v w, Feasible z v w ∧ F z v w = r}

variable {θ z u v w : ℝ}

theorem Feasible.z_mem (hf : Feasible z v w) : z ∈ Icc (0 : ℝ) 1 :=
  ⟨hf.1, by linarith only [hf.2.1,hf.2.2.1,hf.2.2.2]⟩

private theorem penalty_cap (θ : ℝ) (hv : z ≤ v) :
    4*penalty θ z v = cap (2*min θ z) (2*z+θ-v) := by
  unfold cap penalty
  rcases le_total θ z with ht|ht
  · rw [min_eq_left ht, max_eq_right (by linarith only [ht,hv] : θ-v ≤ 0),
      show 2*z+θ-v-2*θ = 2*z-θ-v by ring]
    ring
  rw [min_eq_right ht, max_eq_right (by linarith only [ht,hv] : 2*z-θ-v ≤ 0),
    show 2*z+θ-v-2*z = θ-v by ring]
  ring

/-- Simultaneous midpoint convexity and monotonicity. -/
theorem penalty_pair (hθ : 0 ≤ θ) (hz : 0 ≤ z) (hv : z ≤ v) (hw : z ≤ w)
    (hu : v+w ≤ 2*u) : 2*penalty θ z u ≤ penalty θ z v + penalty θ z w := by
  have hzu : z ≤ u := by linarith only [hv,hw,hu]
  obtain ⟨r,hr,he⟩ := cap_support (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    (le_min hθ hz)) (2*z+θ-u)
  have hv' := cap_lower hr (2*z+θ-v)
  have hw' := cap_lower hr (2*z+θ-w)
  rw [← penalty_cap θ hv] at hv'
  rw [← penalty_cap θ hw] at hw'
  rw [← penalty_cap θ hzu] at he
  linarith only [hv',hw',he,mul_le_mul_of_nonneg_right hu hr.1]

theorem pairScore_midpoint (hθ : 0 ≤ θ) (hf : Feasible z v w) :
    pairScore θ z v w ≤ 2 * wing θ z ((v+w)/2) := by
  have h := penalty_pair hθ hf.1 hf.2.1 hf.2.2.1
    (show v+w ≤ 2*((v+w)/2) by linarith)
  unfold pairScore wing
  linarith only [h]

theorem adjusted_at_edge (θ z : ℝ) :
    adjustedScore θ z ((1+z)/2) ((1+z)/2) = shortScore θ z := by
  unfold adjustedScore pairScore wing penalty shortScore
  dsimp only
  rw [show 2*z+θ-(1+z)/2 = θ-(1-3*z)/2 by ring,
    show 2*z-θ-(1+z)/2 = -θ-(1-3*z)/2 by ring]
  ring

theorem adjustedScore_le (hθ : 0 ≤ θ) (hf : Feasible z v w) :
    adjustedScore θ z v w ≤ shortScore θ z := by
  rw [← adjusted_at_edge]
  have h := penalty_pair hθ hf.1 hf.2.1 hf.2.2.1
    (show v+w ≤ 2*((1+z)/2) by linarith only [hf.2.2.2])
  unfold adjustedScore pairScore wing
  linarith only [h]

theorem adjusted_isGreatest (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsGreatest (scoreSet (adjustedScore θ)) (shortValue θ) := by
  have hz := shortPoint_mem hθ
  constructor
  · exact ⟨shortPoint θ, (1+shortPoint θ)/2, (1+shortPoint θ)/2,
      ⟨hz.1, by linarith only [hz.2], by linarith only [hz.2], by linarith⟩,
      (adjusted_at_edge θ _).trans (shortScore_at_point hθ)⟩
  · rintro _ ⟨z,v,w,hf,rfl⟩
    exact (adjustedScore_le hθ.1 hf).trans (shortScore_le hθ hf.z_mem)

end LocalPollard.PeriodicScore
