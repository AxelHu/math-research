import QuadraticRank.Costs

/-! The interpolation and equality cases of the normalized count.
All comparisons are made before division by the pivot rank. -/
noncomputable section
namespace QuadraticRank.Count

/-- h denotes the number of free coefficients lost by one row
after subtracting w, so h = w*(u+b-1) + M w. -/
def normalized (A h u j l c d w R s : ℝ) : ℝ :=
  A + j*h - c*d - l*(u-j) + R - w*s

variable {A B h b u j l c d w R s n : ℝ}

theorem identity (diff : B-A = u*h - c*(b*u + M (u-1)))
    (hd : d = j*b + M (j-1)) :
    u * normalized A h u j l c d w R s =
      (u-j)*A + j*B + u*((u-j)*(c*j/2-l) + (R-w*s)) := by
  unfold normalized
  unfold M at diff hd
  rw [hd]
  linarith only [congrArg (fun y : ℝ => j*y) diff]

/-- Unless the relation count and the interpolation penalty both
vanish the lower bound is strictly above the smaller family. -/
theorem narrow (hu : 0 < u) (hl : 0 < l) (hj : l ≤ j) (hju : j ≤ u)
    (hc : 2 ≤ c) (rel : w*s ≤ R)
    (diff : B-A = u*h - c*(b*u + M (u-1)))
    (hd : d = j*b + M (j-1)) :
    min A B ≤ normalized A h u j l c d w R s ∧
    (normalized A h u j l c d w R s ≤ min A B →
      R = w*s ∧ (j = u ∨ (c = 2 ∧ j = l))) := by
  have hj' := hl.trans_le hj
  have hgap : 0 ≤ c*j/2-l := by linarith [mul_le_mul_of_nonneg_right hc hj'.le]
  have low : u * min A B ≤ (u-j)*A + j*B := by
    linarith only [mul_le_mul_of_nonneg_left (min_le_left A B) (sub_nonneg.mpr hju),
      mul_le_mul_of_nonneg_left (min_le_right A B) hj'.le]
  have eqn := identity (R:=R) (w:=w) (s:=s) (l:=l) diff hd
  have penalty := mul_nonneg (sub_nonneg.mpr hju) hgap
  have bd : u * (min A B + ((u-j)*(c*j/2-l)+(R-w*s))) ≤
      u * normalized A h u j l c d w R s := by
    rw [eqn, mul_add u (min A B)]
    exact add_le_add_left low _
  have norm := le_of_mul_le_mul_left bd hu
  constructor
  · linarith
  · intro cap
    have zero : (u-j)*(c*j/2-l) = 0 := by linarith
    refine ⟨by linarith,?_⟩
    rcases mul_eq_zero.mp zero with hit | hit
    · exact Or.inl (sub_eq_zero.mp hit).symm
    right
    have eq : c = 2 := by
      by_contra ne
      have gt := mul_lt_mul_of_pos_right (lt_of_le_of_ne hc (Ne.symm ne)) hj'
      linarith
    exact ⟨eq,by rw [eq] at hit; linarith⟩

theorem wide (hl : 0 < l) (hj : l ≤ j) (hju : j ≤ u)
    (hw : 1 ≤ w) (hh : h = w*(u+b-1) + M w)
    (hn : n = l+b+(j-l)-1) (hh₀ : 0 ≤ h)
    (excess : c*d + w*s ≤ w*l*n + R) :
    A < normalized A h u j l c d w R s := by
  have hw' : 0 < M w := by
    unfold M
    have : 0 < w := by linarith
    positivity
  have gap := mul_nonneg (sub_nonneg.mpr hj) hh₀
  have free := mul_nonneg (mul_nonneg hl.le (sub_nonneg.mpr hw)) (sub_nonneg.mpr hju)
  unfold normalized
  rw [hn] at excess
  linarith only [excess, free, gap, mul_pos hl hw',
    congrArg (fun y : ℝ => l*y) hh]

end QuadraticRank.Count
