import QuadraticRank.Interpolation

/-! Complete numerical case split for the normalized count. -/
noncomputable section
namespace QuadraticRank.Count

variable {l n d θ s c w R : ℝ}

private theorem small_width (hc : c = 1 ∨ c = 2 ∨ 3 ≤ c)
    (hw : w = 1 ∨ 2 ≤ w) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (cap : d ≤ l*n-s) (hθ : d = θ*(l*n)) (hR : 0 ≤ R)
    (two : c = 2 → 0 < s → s < R)
    (many : 3 ≤ c → 0 < s → c*θ*s < R)
    (small : ¬ c*d + w*s ≤ w*l*n + R) :
    2 ≤ c ∧ w*s ≤ R ∧ (R = w*s → s = 0) := by
  have wc : w < c := by
    by_contra! h
    have hw' : 0 ≤ w := by rcases hw with h | h <;> linarith
    exact small (by linarith only [hR,mul_le_mul_of_nonneg_right h hd,
      mul_le_mul_of_nonneg_left cap hw'])
  have lower : 2 ≤ c := by
    rcases hw with rfl | hw <;> rcases hc with h | h | h <;> linarith
  refine ⟨lower,?_⟩
  rcases hs.eq_or_lt with rfl | hs
  · simp [hR]
  have strict : w*s < R := by
    rcases hc with hc | hc | hc
    · linarith
    · have wh : w = 1 := by rcases hw with h | h <;> linarith
      rw [wh,one_mul]
      exact two hc hs
    have threshold : w < c*θ := by
      by_contra! big
      have slack := mul_le_mul_of_nonneg_right big (hd.trans cap)
      have substD := congrArg (fun y : ℝ => c*y) hθ
      exact small (by linarith only [slack,substD,many hc hs])
    exact (mul_lt_mul_of_pos_right threshold hs).trans (many hc hs)
  exact ⟨strict.le,fun he => (strict.ne he.symm).elim⟩

/-- Once the dimension and incidence inputs have been checked, the
normalized count can reach the minimum only at zero relation dimension
and one of the two indicated endpoint cases. -/
theorem normalized_bound {A B b u h j : ℝ}
    (hu : 0 < u) (hl : 0 < l) (hj : l ≤ j) (hju : j ≤ u)
    (hc : c = 1 ∨ c = 2 ∨ 3 ≤ c) (hw : w = 1 ∨ 2 ≤ w)
    (hh : h = w*(u+b-1) + M w) (hh₀ : 0 ≤ h)
    (hn : n = l+b+(j-l)-1) (hd : 0 ≤ d) (hdj : d = j*b + M (j-1))
    (diff : B-A = u*h - c*(b*u + M (u-1)))
    (hs : 0 ≤ s) (cap : d ≤ l*n-s) (hθ : d = θ*(l*n)) (hR : 0 ≤ R)
    (two : c = 2 → 0 < s → s < R)
    (many : 3 ≤ c → 0 < s → c*θ*s < R) :
    min A B ≤ normalized A h u j l c d w R s ∧
    (normalized A h u j l c d w R s ≤ min A B →
      s = 0 ∧ R = 0 ∧ (j = u ∨ (c = 2 ∧ j = l))) := by
  by_cases big : c*d + w*s ≤ w*l*n + R
  · have hw' : 1 ≤ w := by rcases hw with h | h <;> linarith
    have high := lt_of_le_of_lt (min_le_left A B) (wide hl hj hju hw' hh hn hh₀ big)
    exact ⟨high.le,fun he => (high.not_ge he).elim⟩
  obtain ⟨low,relation,tight⟩ := small_width hc hw hs hd cap hθ hR two many big
  obtain ⟨bound,condition⟩ := narrow hu hl hj hju low relation diff hdj
  refine ⟨bound,fun he => ?_⟩
  obtain ⟨eq,remaining⟩ := condition he
  exact ⟨tight eq,by rw [eq,tight eq,mul_zero],remaining⟩

end QuadraticRank.Count
