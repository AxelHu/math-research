import SmoothImages.Concentration

noncomputable section

open Real

namespace SmoothImages

variable {ι : Type*} [Fintype ι]

/-- Finite expectation notation, also used for conditional expectations on a fiber. -/
def av (p X : ι → ℝ) : ℝ := ∑ i, p i * X i

theorem av_sub (p X Y : ι → ℝ) :
    av p (fun i => X i - Y i) = av p X - av p Y := by
  simp only [av, mul_sub, Finset.sum_sub_distrib]

theorem av_mul (p X : ι → ℝ) (b : ℝ) :
    av p (fun i => X i * b) = av p X * b := by
  simp only [av, Finset.sum_mul, mul_assoc]

theorem mul_av (p X : ι → ℝ) (b : ℝ) :
    av p (fun i => b * X i) = b * av p X := by
  simp only [av, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p X Y : ι → ℝ}

theorem av_const (hs : ∑ i, p i = 1) (c : ℝ) : av p (fun _ => c) = c := by
  rw [av, ← Finset.sum_mul, hs, one_mul]

theorem av_le (hp : ∀ i, 0 < p i) (h : ∀ i, X i ≤ Y i) : av p X ≤ av p Y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i).le

theorem av_pos (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hX : ∀ i, 0 < X i) : 0 < av p X := by
  have hne : Nonempty ι := by
    by_contra! hempty
    simp at hs
  exact Finset.sum_pos (fun i _ => mul_pos (hp i) (hX i)) Finset.univ_nonempty

theorem functional_def (p X : ι → ℝ) :
    functional p X = av p (fun i => X i * (log (X i) - log (av p X))) := by
  simp only [mul_sub, av_sub, av_mul]
  rfl

/-- Supporting linear functional at any positive reference observable. -/
theorem functional_tangent (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hX : ∀ i, 0 < X i) (hY : ∀ i, 0 < Y i) :
    av p (fun i => X i * (log (Y i) - log (av p Y))) ≤ functional p X := by
  have ha := av_pos hp hs hX
  have hb := av_pos hp hs hY
  have h (i : ι) :
      X i * (log (Y i) - log (av p Y)) - X i * (log (X i) - log (av p X)) ≤
        Y i * (av p X / av p Y) - X i := by
    have h₀ := div_pos ha hb
    have hm := mul_pos (hY i) h₀
    have h₁ := log_le_sub_one_of_pos (div_pos hm (hX i))
    rw [log_div hm.ne' (hX i).ne', log_mul (hY i).ne' h₀.ne', log_div ha.ne' hb.ne'] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (hX i).le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ (hX i).ne', mul_one] at h₂
    linarith
  have hsum := av_le hp h
  rw [av_sub, av_sub, av_mul, mul_div_cancel₀ _ hb.ne', sub_self] at hsum
  rw [functional_def]
  exact sub_nonpos.mp hsum

variable {Ω : Type*} [Fintype Ω]

theorem av_swap (p : ι → ℝ) (r : Ω → ℝ) (W : ι → Ω → ℝ) :
    av p (fun i => av r (W i)) = av r (fun j => av p (fun i => W i j)) := by
  simp only [av, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem functional_jensen {r : Ω → ℝ} {W : ι → Ω → ℝ}
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (hr : ∀ j, 0 < r j) (ht : ∑ j, r j = 1) (hW : ∀ i j, 0 < W i j) :
    functional p (fun i => av r (W i)) ≤ av r (fun j => functional p (fun i => W i j)) := by
  let Y (i : ι) := av r (W i)
  let Z (i : ι) := log (Y i) - log (av p Y)
  have hy : ∀ i, 0 < Y i := fun i => av_pos hr ht (hW i)
  rw [functional_def]
  change av p (fun i => av r (W i) * Z i) ≤ _
  simp_rw [← av_mul]
  rw [av_swap]
  exact av_le hr fun j => functional_tangent hp hs (fun i => hW i j) hy

end SmoothImages
